// Differential test: original OcTreeNode::getMaxChildLogOdds (extracted) vs a candidate (bitwise result).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct N { struct N** children; float v; } N;
float getMaxChildLogOdds(const N*);
float cand_getMaxChildLogOdds(const N*);
static uint64_t s = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static float val(void) {
  static const float v[] = {0.0f, -0.0f, 3.5f, -2.0f, -3.4028235e38f, 3.4028235e38f};
  int r = rnd() % 10; union { uint32_t u; float f; } x;
  if (r < 6) return v[r];
  if (r == 6) return __builtin_nanf("");
  if (r == 7) return -__builtin_inff();
  x.u = (uint32_t)rnd(); return x.f;
}
int main(int argc, char** argv) {
  long iters = argc > 1 ? atol(argv[1]) : 200000, bad = 0;
  static N c[8]; static N* a[8]; N n;
  for (long it = 0; it < iters; it++) {
    n.children = (rnd() % 16) ? a : 0;
    for (int i = 0; i < 8; i++) { a[i] = (rnd() % 4) ? &c[i] : 0; c[i].v = val(); }
    float x = getMaxChildLogOdds(&n), y = cand_getMaxChildLogOdds(&n);
    uint32_t ux, uy; memcpy(&ux, &x, 4); memcpy(&uy, &y, 4);
    if (ux != uy && bad++ < 5) printf("mismatch it=%ld %08x %08x\n", it, ux, uy);
  }
  printf("%ld runs, %ld mismatches\n", iters, bad);
  return bad != 0;
}
