#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { unsigned char *data; unsigned width; } Master;
unsigned char *_ZNK15nav2_costmap_2d9Costmap2D10getCharMapEv(const Master *m) {
    return m->data;
}
unsigned _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsXEv(const Master *m) {
    return m->width;
}

typedef void Merge(void *, Master *, int, int, int, int);
extern Merge updateWithMax, candidate;

static uint32_t rng = 0x8391ed46;
static uint32_t next(void) {
    rng = rng * 1664525u + 1013904223u;
    return rng >> 8;
}

int main(int argc, char **argv) {
    enum { Capacity = 2 * 130 * 16 + 64 };
    const unsigned trials = argc == 2 && strcmp(argv[1], "--profile") == 0 ? 512 : 16000;
    unsigned char original[Capacity], patched[Capacity];
    for (unsigned trial = 0; trial < trials; ++trial) {
        const unsigned width = trial % 4 ? 1 + next() % 130 : 65;
        const unsigned height = 1 + next() % 16;
        const unsigned size = width * height;
        const unsigned gap = trial % 5 == 0 ? size / 2 : size + 32;
        const unsigned master = trial & 1 ? gap : 0;
        const unsigned layer = trial & 1 ? 0 : gap;
        const int x0 = trial % 3 ? 0 : (int)(next() % (width + 1));
        const int y0 = (int)(next() % (height + 1));
        const int x1 = trial % 3 ? (int)width : x0 + (int)(next() % (width - x0 + 1));
        const int y1 = y0 + (int)(next() % (height - y0 + 1));
        for (unsigned i = 0; i < Capacity; ++i) {
            const unsigned value = next() % 16;
            original[i] = value < 4 ? 255 : value < 7 ? 254 : value < 9 ? 0 : (unsigned char)next();
        }
        memcpy(patched, original, sizeof original);
        unsigned char left[512] = {0}, right[512] = {0};
        left[137] = right[137] = 1;
        unsigned char *src_left = original + layer, *src_right = patched + layer;
        memcpy(left + 272, &src_left, sizeof src_left);
        memcpy(right + 272, &src_right, sizeof src_right);
        Master original_master = {original + master, width};
        Master patched_master = {patched + master, width};
        updateWithMax(left, &original_master, x0, y0, x1, y1);
        candidate(right, &patched_master, x0, y0, x1, y1);
        assert(memcmp(original, patched, sizeof original) == 0);
    }
    printf("%u matching costmap merges\n", trials);
}
