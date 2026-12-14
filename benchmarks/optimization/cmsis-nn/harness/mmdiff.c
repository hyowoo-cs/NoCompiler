// Differential test of arm_nn_mat_mult_nt_t_s8: the original and a patched libcmsis-nn.so, loaded side by
// side (dlopen RTLD_LOCAL), on random shapes (rows 1..9, columns 1..80 so the 16-column loop runs 0..5
// times with every tail), row strides, offsets, per-channel multipliers and shifts, with and without bias.
// -128/127 operands are frequent. The output carries guard bytes on both sides; any byte difference fails.
// usage: mmdiff ORIG.so PATCHED.so [CASES] [SEED]
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "arm_nnsupportfunctions.h"

typedef arm_cmsis_nn_status (*mm_fn)(const int8_t *, const int8_t *, const int32_t *, int8_t *, const int32_t *,
                                     const int32_t *, int32_t, int32_t, int32_t, int32_t, int32_t, int32_t,
                                     int32_t, int32_t, int32_t);
static uint64_t s = 0x9e3779b97f4a7c15ull;
static uint32_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (uint32_t)(s >> 16); }
static int32_t range(int32_t lo, int32_t hi) { return lo + (int32_t)(rnd() % (uint32_t)(hi - lo + 1)); }
static int8_t i8(void) { uint32_t r = rnd() % 8; return r == 0 ? -128 : r == 1 ? 127 : (int8_t)rnd(); }
static mm_fn load(const char *p) {
    void *h = dlopen(p, RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); exit(2); }
    return (mm_fn)dlsym(h, "arm_nn_mat_mult_nt_t_s8");
}
enum { G = 16 };
int main(int argc, char **argv) {
    mm_fn f[2] = {load(argv[1]), load(argv[2])};
    int cases = argc > 3 ? atoi(argv[3]) : 2000;
    if (argc > 4) s ^= strtoull(argv[4], 0, 0);
    int bad = 0;
    for (int t = 0; t < cases; t++) {
        int32_t lr = range(1, 9), rr = range(1, 9), rc = range(1, 80);
        int32_t lco = rc + (rnd() % 3 == 0 ? range(1, 7) : 0);
        int32_t rao = rr + (rnd() % 3 == 0 ? range(1, 5) : 0);
        int32_t loff = rnd() % 4 == 0 ? (rnd() % 2 ? 128 : -127) : range(-127, 128);
        int32_t doff = range(-128, 127);
        int32_t amin = range(-128, 0), amax = range(amin, 127);
        if (rnd() % 2) { amin = -128; amax = 127; }
        int8_t *lhs = malloc((size_t)lr * lco), *rhs = malloc((size_t)rr * rc);
        for (int i = 0; i < lr * lco; i++) lhs[i] = i8();
        for (int i = 0; i < rr * rc; i++) rhs[i] = i8();
        int32_t *bias = malloc(sizeof(int32_t) * rr), *mul = malloc(sizeof(int32_t) * rr),
                *sh = malloc(sizeof(int32_t) * rr);
        for (int i = 0; i < rr; i++) {
            uint32_t k = rnd() % 4;
            bias[i] = k == 0 ? (int32_t)rnd() : range(-100000, 100000);
            k = rnd() % 4;
            mul[i] = k == 0 ? 0x7fffffff : k == 1 ? 0x40000000 : (int32_t)(0x40000000u + rnd() % 0x3fffffffu);
            k = rnd() % 5;
            sh[i] = k == 0 ? -31 : k == 1 ? 1 : k == 2 ? 0 : range(-12, -1);
        }
        size_t n = (size_t)lr * rao;
        int8_t *out[2];
        for (int v = 0; v < 2; v++) {
            out[v] = malloc(n + 2 * G);
            memset(out[v], 0x5a, n + 2 * G);
        }
        const int32_t *bp = rnd() % 4 == 0 ? NULL : bias;
        for (int v = 0; v < 2; v++)
            f[v](lhs, rhs, bp, out[v] + G, mul, sh, lr, rr, rc, loff, doff, amin, amax, rao, lco);
        if (memcmp(out[0], out[1], n + 2 * G)) {
            if (bad++ < 5)
                fprintf(stderr, "differ: lhs_rows %d rhs_rows %d rhs_cols %d lco %d rao %d\n", lr, rr, rc, lco, rao);
        }
        free(lhs); free(rhs); free(bias); free(mul); free(sh); free(out[0]); free(out[1]);
    }
    printf("%d cases, %d differ\n", cases, bad);
    return bad != 0;
}
