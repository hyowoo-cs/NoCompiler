#define _GNU_SOURCE
#undef NDEBUG
#include <assert.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "nalutils.h"
#ifndef NAL_TRIALS
#define NAL_TRIALS 12000
#endif

struct Parser {
    void (*init)(NalReader *, const guint8 *, guint);
    gboolean (*read_ue)(NalReader *, guint32 *);
};

static struct Parser load(const char *name, uintptr_t init, uintptr_t read_ue) {
    void *handle = dlopen(name, RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        fprintf(stderr, "%s\n", dlerror());
        return (struct Parser){0};
    }
    Dl_info info;
    assert(dladdr(dlsym(handle, "gst_h264_nal_parser_new"), &info));
    const uintptr_t base = (uintptr_t)info.dli_fbase;
    return (struct Parser){(void *)(base + init), (void *)(base + read_ue)};
}

int main(int argc, char **argv) {
    assert(argc == 3);
    gst_init(NULL, NULL);
    const struct Parser original = load(argv[1], 0x80b20, 0x8119c);
    const struct Parser candidate = load(argv[2], 0x80b20, 0x8119c);
    assert(original.init && candidate.init);
    uint32_t random = 0x219cf9f1;
    unsigned total = 0;
    for (unsigned trial = 0; trial < NAL_TRIALS; ++trial) {
        guint8 data[128];
        const unsigned size = trial % sizeof data;
        for (unsigned i = 0; i < size; ++i) {
            random ^= random << 13;
            random ^= random >> 17;
            random ^= random << 5;
            data[i] = trial % 4 == 0 ? random & 3 : random & 255;
        }
        if (trial % 5 == 0 && size >= 6) {
            const guint8 prefix[] = {0, 0, 3, 0, 0, 3};
            memcpy(data, prefix, sizeof prefix);
        }
        NalReader left = {0}, right = {0};
        original.init(&left, data, size);
        candidate.init(&right, data, size);
        for (unsigned i = 0; i < 150; ++i) {
            guint32 x = 0x13579bdf, y = x;
            const gboolean l = original.read_ue(&left, &x);
            const gboolean r = candidate.read_ue(&right, &y);
            assert(l == r && x == y);
            assert(left.byte == right.byte && left.n_epb == right.n_epb &&
                   left.bits_in_cache == right.bits_in_cache && left.first_byte == right.first_byte &&
                   left.epb_cache == right.epb_cache && left.cache == right.cache &&
                   left.rbsp_bits == right.rbsp_bits && left.rbsp_stop_bit == right.rbsp_stop_bit);
            ++total;
            if (!l) break;
        }
    }
    printf("%u matching Exp-Golomb reads\n", total);
}
