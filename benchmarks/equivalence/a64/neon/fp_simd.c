/* Error-bounded equivalence (`--approx`): scalar reductions as written against NEON versions
   that add in a different order (lanes, then pairwise). */
#include <arm_neon.h>

void dot4(double *o, const double *a, const double *b) {
  *o = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];
}
void dot4v(double *o, const double *a, const double *b) {
  float64x2_t s = vmulq_f64(vld1q_f64(a), vld1q_f64(b));
  s = vfmaq_f64(s, vld1q_f64(a + 2), vld1q_f64(b + 2));
  s = vpaddq_f64(s, s);
  vst1q_lane_f64(o, s, 0);
}

void sum8(double *o, const double *a) {
  double s = a[0];
  for (int i = 1; i < 8; i++) s += a[i];
  *o = s;
}
void sum8v(double *o, const double *a) {
  float64x2_t s = vaddq_f64(vaddq_f64(vld1q_f64(a), vld1q_f64(a + 2)),
                            vaddq_f64(vld1q_f64(a + 4), vld1q_f64(a + 6)));
  s = vpaddq_f64(s, s);
  vst1q_lane_f64(o, s, 0);
}

void sum8f(float *o, const float *a) {
  float s = a[0];
  for (int i = 1; i < 8; i++) s += a[i];
  *o = s;
}
void sum8fv(float *o, const float *a) {
  float32x4_t s = vaddq_f32(vld1q_f32(a), vld1q_f32(a + 4));
  s = vpaddq_f32(s, s);
  s = vpaddq_f32(s, s);
  vst1q_lane_f32(o, s, 0);
}

void sub2(double *o, const double *a, const double *b) {
  double a0 = a[0], a1 = a[1], b0 = b[0], b1 = b[1];
  o[0] = a0 - b0;
  o[1] = a1 - b1;
}
void sub2v(double *o, const double *a, const double *b) {
  vst1q_f64(o, vsubq_f64(vld1q_f64(a), vld1q_f64(b)));
}
