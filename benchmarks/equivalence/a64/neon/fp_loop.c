/* Reduction loops for error-bounded equivalence (`--approx --fp-trip`): the same loop compiled
   with -ffp-contract=off (fmul; fadd) and -ffp-contract=fast (fmadd), one element per iteration. */
void dotn(double *o, const double *x, const double *y, long n) {
  double s = 0;
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) s += x[i] * y[i];
  *o = s;
}

void dotnf(float *o, const float *x, const float *y, long n) {
  float s = 0;
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) s += x[i] * y[i];
  *o = s;
}

void sumn(double *o, const double *x, long n) {
  double s = 0;
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) s += x[i];
  *o = s;
}
