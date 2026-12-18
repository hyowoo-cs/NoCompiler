// Differential test of arm_depthwise_conv_3x3_s8: the original and a patched libcmsis-nn.so, loaded side by
// side (dlopen RTLD_LOCAL), on random shapes, strides, paddings, offsets, multipliers and shifts (edges:
// -128/127 inputs, multiplier 2^31-1 and 2^30, shifts -31..+1, huge biases, narrow activation ranges).
// Output buffers carry guard bytes on both sides; any byte difference is a failure.
// usage: dwdiff ORIG.so PATCHED.so [CASES] [SEED] [SYMBOL]
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "arm_nnfunctions.h"

typedef arm_cmsis_nn_status (*dw_fn)(const cmsis_nn_context *, const cmsis_nn_dw_conv_params *,
                                     const cmsis_nn_per_channel_quant_params *, const cmsis_nn_dims *,
                                     const int8_t *, const cmsis_nn_dims *, const int8_t *, const cmsis_nn_dims *,
                                     const int32_t *, const cmsis_nn_dims *, int8_t *);
static uint64_t s = 0x9e3779b97f4a7c15ull;
static uint32_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (uint32_t)(s >> 16); }
static int32_t range(int32_t lo, int32_t hi) { return lo + (int32_t)(rnd() % (uint32_t)(hi - lo + 1)); }
static int8_t i8(void) { uint32_t r = rnd() % 8; return r == 0 ? -128 : r == 1 ? 127 : (int8_t)rnd(); }
static dw_fn load(const char *p, const char *symbol) {
    void *h = dlopen(p, RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); exit(2); }
    dw_fn fn = (dw_fn)dlsym(h, symbol);
    if (!fn) { fprintf(stderr, "%s\n", dlerror()); exit(2); }
    return fn;
}
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    const char *symbol = argc > 5 ? argv[5] : "arm_depthwise_conv_3x3_s8";
    dw_fn f[2] = {load(argv[1], symbol), load(argv[2], symbol)};
    int general = strcmp(symbol, "arm_depthwise_conv_s8") == 0;
    int cases = argc > 3 ? atoi(argv[3]) : 2000;
    if (argc > 4) s ^= strtoull(argv[4], 0, 0);
    int bad = 0, ran = 0;
    for (int t = 0; t < cases; t++) {
        cmsis_nn_dims in = {1, range(1, 12), range(1, 12), range(1, 24)};
        cmsis_nn_dw_conv_params p = {0};
        p.ch_mult = general ? (int32_t[]){1, 4, 8}[t % 3] : 1;
        p.stride.w = range(1, 2); p.stride.h = range(1, 2);
        p.padding.w = range(0, 1); p.padding.h = range(0, 1);
        p.dilation.w = p.dilation.h = 1;
        p.input_offset = rnd() % 4 == 0 ? (rnd() % 2 ? 128 : -127) : range(-127, 128);
        p.output_offset = range(-128, 127);
        int32_t a = range(-128, 127), b = range(-128, 127);
        p.activation.min = a < b ? a : b; p.activation.max = a < b ? b : a;
        if (rnd() % 3 == 0) { p.activation.min = -128; p.activation.max = 127; }
        int channels = in.c * p.ch_mult;
        cmsis_nn_dims fl = {1, 3, 3, channels}, bd = {1, 1, 1, channels};
        cmsis_nn_dims out = {1, (in.h + 2 * p.padding.h - 3) / p.stride.h + 1, (in.w + 2 * p.padding.w - 3) / p.stride.w + 1, channels};
        if (out.h < 1 || out.w < 1) continue;
        int ni = in.h * in.w * in.c, nf = 9 * channels, no = out.h * out.w * out.c;
        int8_t *x = malloc(ni + 8), *k = malloc(nf + 8), *o[2];
        int32_t *bias = malloc(4 * channels), *mult = malloc(4 * channels), *shift = malloc(4 * channels);
        for (int i = 0; i < ni + 8; i++) x[i] = i8();
        for (int i = 0; i < nf + 8; i++) k[i] = i8();
        for (int i = 0; i < channels; i++) {
            uint32_t r = rnd() % 6;
            bias[i] = r == 0 ? (int32_t)rnd() : r == 1 ? 0 : range(-40000, 40000);
            r = rnd() % 5;
            mult[i] = r == 0 ? 0x7fffffff : r == 1 ? 0x40000000 : 0x40000000 + (int32_t)(rnd() % 0x40000000u);
            r = rnd() % 6;
            shift[i] = r == 0 ? -31 : r == 1 ? 1 : r == 2 ? 0 : range(-12, -1);
        }
        cmsis_nn_per_channel_quant_params q = {mult, shift};
        cmsis_nn_context ctx = {0, 0};
        int rc[2];
        const int32_t *bp = rnd() % 8 ? bias : NULL;
        for (int j = 0; j < 2; j++) {
            o[j] = malloc(no + 32);
            memset(o[j], 0x5a, no + 32);
            rc[j] = f[j](&ctx, &p, &q, &in, x, &fl, k, &bd, bp, &out, o[j] + 16);
        }
        if (rc[0] != rc[1] || memcmp(o[0], o[1], no + 32)) {
            if (bad++ < 5) printf("DIFF case %d: in %dx%dx%d stride %d,%d pad %d,%d rc %d/%d\n", t, in.h, in.w, in.c,
                                  p.stride.h, p.stride.w, p.padding.h, p.padding.w, rc[0], rc[1]);
        }
        ran++;
        free(x); free(k); free(bias); free(mult); free(shift); free(o[0]); free(o[1]);
    }
    printf("%d cases, %d differ\n", ran, bad);
    return bad != 0;
}
