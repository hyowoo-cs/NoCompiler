/* Floating-point results returned in d0/s0 (`--approx --fp-out d0`): the same functions compiled
   with -ffp-contract=off (fmul; fadd) and -ffp-contract=fast (fmadd). */
double axpyr(double a, double x, double y) { return a * x + y; }

float axpyrf(float a, float x, float y) { return a * x + y; }

double dotr(const double *x, const double *y, long n) {
  double s = 0;
#pragma clang loop vectorize(disable) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) s += x[i] * y[i];
  return s;
}
