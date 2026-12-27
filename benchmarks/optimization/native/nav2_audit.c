// Native check of the December Jazzy package. Layouts come from its accessors.
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

enum { W = 512, H = 320, N = W * H, MAX = 1006 * 1674, TRIALS = 41 };
typedef unsigned char Byte;
typedef void Merge(void *, void *, int, int, int, int);
extern Merge original, patched;
static struct {
    Byte self[280], master[56];
    Byte dst[MAX], layer[MAX], initial[MAX], ref[MAX];
} grid;

static uint64_t now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return ts.tv_sec * 1000000000ULL + ts.tv_nsec;
}

static uint64_t misses(int fd) {
    uint64_t n = 0;
    if (fd >= 0 && read(fd, &n, sizeof n) != sizeof n) {
        perror("read counter");
        exit(1);
    }
    return n;
}

static int compare(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(double *values) {
    qsort(values, TRIALS, sizeof *values, compare);
    return values[TRIALS / 2];
}

enum Input { MIXED, GROUPED, SPARSE, REPEAT, ALWAYS, MAP };
static void prepare(enum Input kind, unsigned seed) {
    static Byte costs[N], base[N];
    srand(seed);
    for (int i = 0; i < N; i++) {
        costs[i] = rand() % 5 ? rand() % 255 : 255;
        base[i] = rand() % 7 ? rand() % 255 : 255;
        if (kind == SPARSE) {
            costs[i] = rand() % 20 ? 0 : 254;
            base[i] = 0;
        } else if (kind == ALWAYS) {
            costs[i] = 254;
            base[i] = 0;
        }
    }
    int next = 0;
    // The grouped and mixed cases use exactly the same pairs of bytes.
    for (int pass = 0; pass < (kind == GROUPED ? 3 : 1); pass++) {
        for (int i = 0; i < N; i++) {
            Byte c = costs[i], m = base[i];
            int path = c == 255 ? 0 : (m == 255 || c > m) ? 2 : 1;
            if (kind == GROUPED && pass != path)
                continue;
            grid.layer[next] = c;
            grid.ref[next] = path == 2 ? c : m;
            grid.initial[next] = kind == REPEAT ? grid.ref[next] : m;
            next++;
        }
    }
}

static void measure(enum Input kind, const char *name, int fd, int w, int h) {
    int cells = w * h;
    memcpy(grid.master + 16, &w, sizeof w);
    Merge *fn[] = {original, patched};
    double ns[2][TRIALS], mpk[2][TRIALS], ratio[TRIALS];
    for (int i = -3; i < TRIALS; i++) {
        if (kind != MAP)
            prepare(kind, 12345 + i + 3);
        for (int j = 0; j < 2; j++) {
            int v = j ^ ((i + 3) % 2);
            memcpy(grid.dst, grid.initial, cells);
            uint64_t m = misses(fd), t = now();
            fn[v](grid.self, grid.master, 0, 0, w, h);
            t = now() - t;
            m = misses(fd) - m;
            if (memcmp(grid.dst, grid.ref, cells)) {
                fprintf(stderr, "%s failed, variant %d, trial %d\n", name, v, i);
                exit(1);
            }
            if (i >= 0) {
                ns[v][i] = (double)t / cells;
                mpk[v][i] = (double)m * 1000 / cells;
            }
        }
        if (i >= 0)
            ratio[i] = ns[0][i] / ns[1][i];
    }
    double speed = median(ratio);
    printf("%-12s %6.3f %6.3f %6.3f [%5.3f,%5.3f]", name, median(ns[0]), median(ns[1]), speed,
           ratio[TRIALS / 4], ratio[3 * TRIALS / 4]);
    if (fd >= 0)
        printf(" %8.2f %8.2f", median(mpk[0]), median(mpk[1]));
    puts("");
}

// Pinned P5 maps with negate=0 and occupied_thresh=0.65. Use each
// complete map as the layer, first on a free and then on an unknown master.
static void map(const char *file, double free_thresh, int fd) {
    char buf[128];
    int w, h;
    FILE *fp = fopen(file, "rb");
    if (!fp || !fgets(buf, sizeof buf, fp) || strcmp(buf, "P5\n"))
        exit(1);
    do {
        if (!fgets(buf, sizeof buf, fp))
            exit(1);
    } while (buf[0] == '#');
    if (sscanf(buf, "%d%d", &w, &h) != 2 || w <= 0 || h <= 0 || w > MAX / h ||
        !fgets(buf, sizeof buf, fp) || strcmp(buf, "255\n") ||
        fread(grid.layer, 1, w * h, fp) != (size_t)(w * h))
        exit(1);
    fclose(fp);
    for (int i = 0; i < w * h; ++i) {
        double occupancy = (255 - grid.layer[i]) / 255.0;
        grid.layer[i] = occupancy > 0.65 ? 254 : occupancy < free_thresh ? 0 : 255;
    }
    puts(file);
    for (int base = 0; base <= 255; base += 255) {
        memset(grid.initial, base, w * h);
        for (int i = 0; i < w * h; ++i)
            grid.ref[i] = grid.layer[i] == 255 ? base : grid.layer[i];
        measure(MAP, base ? "unknown" : "free", fd, w, h);
    }
}

int main(void) {
    Byte *data = grid.dst, *layer = grid.layer;
    grid.self[137] = 1;
    memcpy(grid.self + 272, &layer, sizeof layer);
    memcpy(grid.master + 48, &data, sizeof data);
    struct perf_event_attr attr = {.size = sizeof attr,
                                   .type = PERF_TYPE_HARDWARE,
                                   .config = PERF_COUNT_HW_BRANCH_MISSES,
                                   .exclude_kernel = 1,
                                   .exclude_hv = 1};
    int fd = syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
    if (fd < 0)
        perror("branch misses unavailable");
    puts("               ns/cell       ratio   [Q1, Q3]     misses/1k cells (old,new)");
    const char *names[] = {"mixed", "grouped", "5% lethal", "re-merge", "always store"};
    for (int k = MIXED; k <= ALWAYS; k++)
        measure(k, names[k], fd, W, H);
    map("tb3_sandbox.pgm", 0.196, fd);
    map("depot.pgm", 0.25, fd);
    map("warehouse.pgm", 0.10, fd);
    if (fd >= 0)
        close(fd);
}
