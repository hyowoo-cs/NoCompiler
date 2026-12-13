// Differential test: original computeRayKeys (extracted, warning path cut) vs a candidate.
// `this`: only tree_max_val (+44, u32), resolution (+48, double), resolution_factor (+56, double) are read.
// KeyRay: {OcTreeKey* begin, *end, *cap; OcTreeKey* end_of_ray} (std::vector + iterator), keys 3 x u16.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef struct { uint16_t k[3]; } Key;
typedef struct { Key *b, *e, *c, *end_of_ray; } KeyRay;
typedef struct { char pad[44]; uint32_t tree_max_val; double resolution, resolution_factor; } Tree;
int computeRayKeys(const Tree*, const float* o, const float* e, KeyRay*);
int cand_computeRayKeys(const Tree*, const float* o, const float* e, KeyRay*);
static uint64_t s = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static float uf(float lo, float hi) { return lo + (hi - lo) * (float)(rnd() >> 40) / (float)(1 << 24); }
#define N 200000
static Key A[N], B[N];
int main(int argc, char** argv) {
  long iters = argc > 1 ? atol(argv[1]) : 100000, bad = 0, steps = 0;
  const double res[] = {0.05, 0.1, 0.2, 1.0, 0.025};
  for (long it = 0; it < iters; it++) {
    Tree t; memset(&t, 0, sizeof t);
    t.tree_max_val = 32768; t.resolution = res[rnd() % 5]; t.resolution_factor = 1.0 / t.resolution;
    float o[3], e[3]; int mode = rnd() % 6;
    float span = mode == 5 ? 400.0f : 30.0f;
    for (int i = 0; i < 3; i++) { o[i] = uf(-span, span); e[i] = o[i] + uf(-span, span); }
    if (mode == 1) e[rnd() % 3] = o[rnd() % 3];                  // maybe an axis with zero direction
    if (mode == 2) { int a = rnd() % 3; for (int i = 0; i < 3; i++) if (i != a) e[i] = o[i]; }  // axis-aligned
    if (mode == 3) for (int i = 0; i < 3; i++) { o[i] = (float)(t.resolution * (int)(o[i] / t.resolution)); e[i] = (float)(t.resolution * (int)(e[i] / t.resolution)); }
    if (mode == 4) for (int i = 0; i < 3; i++) e[i] = o[i] + uf(-0.05f, 0.05f);
    KeyRay ra = {A, A + N, A + N, (Key*)0x1234}, rb = {B, B + N, B + N, (Key*)0x5678};
    memset(A, 0xAB, sizeof A); memset(B, 0xAB, sizeof B);
    int x = computeRayKeys(&t, o, e, &ra), y = cand_computeRayKeys(&t, o, e, &rb);
    long na = ra.end_of_ray - A, nb = rb.end_of_ray - B; steps += na;
    if (x != y || na != nb || memcmp(A, B, sizeof A)) { if (bad++ < 5) printf("mismatch it=%ld ret %d/%d n %ld/%ld\n", it, x, y, na, nb); }
  }
  printf("%ld rays, %ld keys, %ld mismatches\n", iters, steps, bad);
  return bad != 0;
}
