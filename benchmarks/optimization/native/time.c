// Linux/AArch64, extracted functions with their original argument layouts.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { W = 1280, H = 128, N = W * H, Trials = 24 };
typedef unsigned char Byte;
static Byte seed[8 * N], out[8 * N], expected[8 * N], layer[N], self[512];
typedef struct {
    Byte *data;
    unsigned sx, sy;
} Master;
Byte *_ZNK15nav2_costmap_2d9Costmap2D10getCharMapEv(Master *m) { return m->data; }
unsigned _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsXEv(Master *m) { return m->sx; }
typedef struct Node {
    struct Node **children;
    float v;
    Byte r, g, b, pad;
} Node;
static Node nodes[4096], children[4096][8], *links[4096][8];
static uint64_t table[3][256];
static uint16_t planes[3][N];

#define PAIR(type, name, ...) extern type old_##name(__VA_ARGS__), new_##name(__VA_ARGS__)
#define MERGE(name) PAIR(void, name, void *, Master *, int, int, int, int)
MERGE(updateWithMax);
MERGE(updateWithMaxWithoutUnknownOverwrite);
MERGE(updateWithOverwrite);
MERGE(updateWithTrueOverwrite);
MERGE(updateWithAddition);
PAIR(void, video_converter_matrix8_table, void *, void *);
PAIR(void, video_chroma_up_h2_u8, void *, void *, int);
PAIR(void, video_chroma_up_h2_u16, void *, void *, int);
PAIR(void, _backup_video_orc_resample_h_2tap_1u8_lq, void *);
PAIR(void, unpack_I420_10LE, void *, int, void *, void **, int *, int, int, int);
PAIR(void, mix_int16_ii, void *, void **, void **, int);
PAIR(void, do_minmax_task, void *);
PAIR(uint32_t, getAverageChildColor, Node *);

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}

static int compare(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
static double median(double *x) {
    qsort(x, Trials, sizeof(double), compare);
    return (x[Trials / 2 - 1] + x[Trials / 2]) / 2;
}

// Each function processes one fresh batch. Reset and comparison are untimed.
typedef void (*Batch)(int);
static void measure(const char *name, Batch batch, int units, int repeats) {
    double old[Trials], candidate[Trials], ratios[Trials];
    for (int i = -2; i < Trials; i++) {
        double elapsed[2] = {0};
        for (int j = 0; j < 2; j++) {
            int variant = j ^ (i >= 0 && (i & 1));
            for (int r = 0; r < repeats; r++) {
                memcpy(out, seed, sizeof out);
                double start = now();
                batch(variant);
                elapsed[variant] += now() - start;
            }
            if (!j)
                memcpy(expected, out, sizeof out);
            else if (memcmp(expected, out, sizeof out)) {
                fprintf(stderr, "%s output mismatch\n", name);
                exit(1);
            }
        }
        if (i >= 0) {
            old[i] = elapsed[0] / units / repeats;
            candidate[i] = elapsed[1] / units / repeats;
            ratios[i] = elapsed[0] / elapsed[1];
        }
    }
    double speed = median(ratios);
    printf("%-42s %7.3f %7.3f %6.3f  [%5.3f,%5.3f]\n", name, median(old), median(candidate), speed,
           ratios[Trials / 4], ratios[3 * Trials / 4]);
    fflush(stdout);
}

#define FN(name) (v ? new_##name : old_##name)
#define GRID(name)                                                                                 \
    static void name(int v) {                                                                      \
        Master m = {out, 512, 320};                                                                \
        FN(name)(self, &m, 0, 0, 512, 320);                                                        \
    }
GRID(updateWithMax)
GRID(updateWithMaxWithoutUnknownOverwrite)
GRID(updateWithOverwrite)
GRID(updateWithAddition)
GRID(updateWithTrueOverwrite)

static void matrix(int v) {
    struct {
        Byte pad[192];
        int width;
        Byte gap[36];
        uint64_t *t[3], bias;
    } data = {{0}, W, {0}, {table[0], table[1], table[2]}, 0};
    for (int i = 0; i < H; i++)
        FN(video_converter_matrix8_table)(&data, out + 4 * W * i);
}
static void chroma8(int v) {
    for (int i = 0; i < H; i++)
        FN(video_chroma_up_h2_u8)(NULL, out + 4 * W * i, W);
}
static void chroma16(int v) {
    for (int i = 0; i < H; i++)
        FN(video_chroma_up_h2_u16)(NULL, out + 8 * W * i, W);
}
static void resample(int v) {
    struct {
        long pad;
        int n, gap[3];
        Byte *dst;
        long skip[3];
        Byte *src;
        Byte rest[568];
        int start, step;
    } ex = {.n = W, .step = 32768};
    for (int i = 0; i < H; i++) {
        ex.src = layer + i * W;
        ex.dst = out + i * W;
        FN(_backup_video_orc_resample_h_2tap_1u8_lq)(&ex);
    }
}
static void unpack(int v) {
    int info[29] = {[23] = 1, [24] = 2}, strides[] = {2 * W, W, W};
    void *p[] = {planes[0], planes[1], planes[2]};
    for (int i = 0; i < H; i++)
        FN(unpack_I420_10LE)(info, 0, out + i * 8 * W, p, strides, 0, i, W);
}
static int channels;
static void mixer(int v) {
    int coeff[] = {512, 512}, *rows[] = {coeff, coeff};
    struct {
        int in, outputs;
        void *pad[2];
        int **matrix;
    } mix = {channels, 3 - channels, {0}, rows};
    void *src = seed, *dst = out;
    FN(mix_int16_ii)(&mix, &src, &dst, N);
}
static void tag(int v) {
    struct {
        int w, h, stride;
        Byte *buf;
    } im = {W, H, W, layer};
    struct {
        int y;
        void *im;
        Byte *max, *min;
    } task = {0, &im, out, out + N / 16};
    for (int i = 0; i < H / 4; i++) {
        task.y = i;
        FN(do_minmax_task)(&task);
    }
}
static int count;
static void color(int v) {
    for (int i = 0; i < N; i++) {
        uint32_t x = FN(getAverageChildColor)(&nodes[i & (count - 1)]);
        memcpy(out + 4 * i, &x, 4);
    }
}

int main(void) {
    srand(1);
    for (size_t i = 0; i < sizeof seed; i++)
        seed[i] = rand();
    for (int i = 0; i < N; i++) {
        layer[i] = rand();
        for (int j = 0; j < 3; j++)
            planes[j][i] = rand() % 1024;
    }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 256; j++)
            table[i][j] = ((uint64_t)rand() << 32) | rand();
    self[137] = 1;
    Byte *ptr = layer;
    memcpy(self + 272, &ptr, sizeof ptr);
    puts("kernel                                      old ns  new ns  speed   [Q1,Q3]");
    for (int i = 0; i < N; i++) {
        if (rand() % 5 == 0)
            layer[i] = 255;
        if (rand() % 7 == 0)
            seed[i] = 255;
    }
#define RUN(f) measure(#f, f, N, 6)
    RUN(updateWithMax);
    RUN(updateWithMaxWithoutUnknownOverwrite);
    RUN(updateWithOverwrite);
    RUN(updateWithAddition);
    RUN(updateWithTrueOverwrite);
    memset(layer, 0, N);
    measure("Max zero layer", updateWithMax, N, 6);
    measure("Overwrite zero layer", updateWithOverwrite, N, 6);
    for (int i = 0; i < N; i++)
        layer[i] = rand();
    RUN(matrix);
    RUN(chroma8);
    RUN(chroma16);
    RUN(resample);
    RUN(unpack);
    for (channels = 1; channels <= 2; channels++)
        measure(channels == 1 ? "mixer 1->2" : "mixer 2->1", mixer, N * (3 - channels), 2);
    measure("minmax per tile", tag, N / 16, 32);
    for (int k = 8; k >= 0; k -= 4) {
        for (int i = 0; i < 4096; i++) {
            nodes[i].children = links[i];
            for (int j = 0; j < 8; j++) {
                children[i][j] = (Node){NULL, 0, rand() % 255, rand() % 255, rand() % 255, 0};
                links[i][j] = (k ? j < k : rand() % 2) ? &children[i][j] : NULL;
            }
        }
        if (k) {
            count = 1;
            measure(k == 8 ? "color hot 8" : "color hot 4", color, N, 2);
        }
        count = 4096;
        measure(k == 8 ? "color 8" : k == 4 ? "color 4" : "color random", color, N, 1);
    }

    // Uniform grids give a predictable branch outcome for the original.
    memset(layer, 255, N);
    measure("Max unknown layer", updateWithMax, N, 16);
    memset(layer, 0, N);
    memset(seed, 0, N);
    measure("Max both free", updateWithMax, N, 16);
    memset(layer, 254, N);
    measure("Max always store", updateWithMax, N, 16);
}
