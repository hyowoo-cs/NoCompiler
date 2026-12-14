/* Map loops vectorized by clang with a scalar remainder (step 4b): two elements per vector
   iteration, then one per remainder iteration; -ffp-contract=off. */
void fma3(double *restrict z, const double *restrict x, const double *restrict y,
          const double *restrict w, long n) {
#pragma clang loop vectorize_width(2) interleave(disable) unroll(disable)
  for (long i = 0; i < n; i++) z[i] = x[i] * y[i] + w[i];
}
