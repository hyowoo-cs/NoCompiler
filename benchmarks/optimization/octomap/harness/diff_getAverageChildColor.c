// Differential test: original ColorOcTreeNode::getAverageChildColor (extracted) vs a candidate.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct N { struct N** children; float v; uint8_t r, g, b, pad; } N;
uint32_t getAverageChildColor(const N*);
uint32_t cand_getAverageChildColor(const N*);
static uint64_t s = 0x2545F4914F6CDD1Dull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static uint8_t byte(void) { int k = rnd() % 4; return k == 0 ? 255 : k == 1 ? 0 : (uint8_t)rnd(); }
int main(int argc, char** argv) {
  long iters = argc > 1 ? atol(argv[1]) : 200000, bad = 0;
  static N c[8]; static N* a[8]; N n;
  for (long it = 0; it < iters; it++) {
    n.children = (rnd() % 16) ? a : 0;
    for (int i = 0; i < 8; i++) {
      a[i] = (rnd() % 4) ? &c[i] : 0;
      c[i].r = byte(); c[i].g = byte(); c[i].b = byte(); c[i].pad = (uint8_t)rnd();
      if (rnd() % 3 == 0) c[i].r = c[i].g = c[i].b = 255;
    }
    uint32_t x = getAverageChildColor(&n), y = cand_getAverageChildColor(&n);
    if (x != y && bad++ < 5) printf("mismatch it=%ld %06x %06x\n", it, x, y);
  }
  printf("%ld runs, %ld mismatches\n", iters, bad);
  return bad != 0;
}
