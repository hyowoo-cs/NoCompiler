/* Map loops for error-bounded equivalence (`--approx --fp-aout`): each element of the output
   array within eps, -ffp-contract=off (fmul; fadd) against -ffp-contract=fast (fmadd). */
void fma3(double *z, const double *x, const double *y, const double *w, long n) {
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) z[i] = x[i] * y[i] + w[i];
}

void sqadd(double *y, const double *x, long n) {
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) y[i] = x[i] * x[i] + y[i];
}

void fma3f(float *z, const float *x, const float *y, const float *w, long n) {
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) z[i] = x[i] * y[i] + w[i];
}

void axpy(double *y, const double *x, double a, long n) {
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) y[i] = a * x[i] + y[i];
}
