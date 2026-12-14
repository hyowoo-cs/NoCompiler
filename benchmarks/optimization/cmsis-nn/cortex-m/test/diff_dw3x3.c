#include "arm_nnfunctions.h"
typedef arm_cmsis_nn_status F(const cmsis_nn_context *, const cmsis_nn_dw_conv_params *,
    const cmsis_nn_per_channel_quant_params *, const cmsis_nn_dims *, const int8_t *,
    const cmsis_nn_dims *, const int8_t *, const cmsis_nn_dims *, const int32_t *,
    const cmsis_nn_dims *, int8_t *);
F dw, dwc;
static long sys(long n, long a, long b, long c) { register long r0 __asm__("r0") = a, r1 __asm__("r1") = b, r2 __asm__("r2") = c, r7 __asm__("r7") = n;
  __asm__ volatile("svc 0" : "+r"(r0) : "r"(r1), "r"(r2), "r"(r7) : "memory"); return r0; }
static uint32_t s = 4242; static uint32_t rnd(void) { s = s * 1664525u + 1013904223u; return s >> 8; }
static int8_t in[12 * 12 * 24], fil[9 * 24], o1[12 * 12 * 24 + 64], o2[12 * 12 * 24 + 64];
static int32_t bias[24], mul[24], sh[24];
static void put(const char *m) { int n = 0; while (m[n]) n++; sys(4, 1, (long)m, n); }
void _start(void) {
  int bad = 0, ran = 0;
  for (int it = 0; it < 3000; it++) {
    int c = 4 * (1 + rnd() % 6), h = 1 + rnd() % 11, w = 1 + rnd() % 11, st = 1 + rnd() % 2, pad = rnd() % 2;
    if (h + 2 * pad < 3 || w + 2 * pad < 3) pad = 1; int oh = (h + 2 * pad - 3) / st + 1, ow = (w + 2 * pad - 3) / st + 1; if (h + 2 * pad < 3 || w + 2 * pad < 3) continue;
    for (int i = 0; i < h * w * c; i++) in[i] = rnd();
    for (int i = 0; i < 9 * c; i++) fil[i] = rnd();
    for (int i = 0; i < c; i++) { bias[i] = (int32_t)(rnd() % 20000) - 10000; mul[i] = (int32_t)(rnd() | 0x40000000u) & 0x7fffffff; sh[i] = (int32_t)(rnd() % 16) - 10; }
    cmsis_nn_context ctx = {0, 0};
    cmsis_nn_dw_conv_params p = {.input_offset = (int32_t)(rnd() % 256) - 128, .output_offset = (int32_t)(rnd() % 256) - 128,
      .ch_mult = 1, .stride = {st, st}, .padding = {pad, pad}, .dilation = {1, 1}, .activation = {-128 + (int)(rnd() % 30), 127 - (int)(rnd() % 30)}};
    cmsis_nn_per_channel_quant_params q = {mul, sh};
    cmsis_nn_dims id = {1, h, w, c}, fd = {1, 3, 3, c}, bd = {1, 1, 1, c}, od = {1, oh, ow, c};
    const int32_t *b = (rnd() % 4) ? bias : 0;
    for (int i = 0; i < (int)sizeof o1; i++) o1[i] = o2[i] = 0x5a;
    int r1 = dw(&ctx, &p, &q, &id, in, &fd, fil, &bd, b, &od, o1);
    int r2 = dwc(&ctx, &p, &q, &id, in, &fd, fil, &bd, b, &od, o2);
    int d = r1 != r2;
    for (int i = 0; i < (int)sizeof o1; i++) d |= o1[i] != o2[i];
    bad += d; ran += r1 == 0;
  }
  put(bad ? "MISMATCH\n" : "all equal\n");
  sys(1, bad ? 1 : (ran < 2000 ? 2 : 0), 0, 0);
}
