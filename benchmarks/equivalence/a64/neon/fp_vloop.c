/* Vectorized reductions (`--approx --fp-trip`, n even): two lanes per iteration in a vector
   accumulator, the lanes added at the end (faddp), against the scalar loop in fp_loop.c. */
#include <arm_neon.h>

void dotv(double *o, const double *x, const double *y, long n) {
  float64x2_t s = vdupq_n_f64(0);
#pragma clang loop unroll(disable)
  for (long i = 0; i < n; i += 2) s = vaddq_f64(s, vmulq_f64(vld1q_f64(x + i), vld1q_f64(y + i)));
  *o = vaddvq_f64(s);
}

void sumv(double *o, const double *x, long n) {
  float64x2_t s = vdupq_n_f64(0);
#pragma clang loop unroll(disable)
  for (long i = 0; i < n; i += 2) s = vaddq_f64(s, vld1q_f64(x + i));
  *o = vaddvq_f64(s);
}
