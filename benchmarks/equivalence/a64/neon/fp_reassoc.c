// error-bounded equivalence (--approx): the order of the operations differs between -O2
// -ffp-contract=off (as written) and -O2 -ffast-math (reassociated, fused)
void dot4(double *o, const double *a, const double *b) { *o = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]; }
void sum4(double *o, const double *a) { *o = a[0] + a[1] + a[2] + a[3]; }
void horner(double *o, const double *c, double x) { *o = ((c[3] * x + c[2]) * x + c[1]) * x + c[0]; }
void axpyf(float *o, const float *a, long i, float k) { *o = a[i + 1] * k + a[2 * i]; }
void sum4f(float *o, const float *a) { *o = a[0] + a[1] + a[2] + a[3]; }
