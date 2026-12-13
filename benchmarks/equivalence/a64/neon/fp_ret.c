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

/* Vector results (`--fp-out v0.0 --fp-out v0.1`, four lanes with --fp32): lane-wise a*b+c,
   fmul+fadd against fmla. */
typedef double v2d __attribute__((vector_size(16)));
typedef float v4f __attribute__((vector_size(16)));
v2d mlav(v2d a, v2d b, v2d c) { return a * b + c; }
v4f mlavf(const v4f *a, const v4f *b, const v4f *c) { return *a * *b + *c; }
