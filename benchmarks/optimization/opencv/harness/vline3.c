// Differential test: original vlineSmooth3N121<uint8_t> code (re-assembled from the .so) vs candidate.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void vline3_orig(const uint16_t *const *src, const void *m, int n, uint8_t *dst, int len);
void vline3(const uint16_t *const *src, const void *m, int n, uint8_t *dst, int len);
static uint64_t s = 88172645463325252ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
int main(void) {
  enum { N = 200 };
  static uint16_t r0[N], r1[N], r2[N];
  static uint8_t d0[N + 16], d1[N + 16];
  long bad = 0, runs = 0;
  for (int it = 0; it < 200000; it++) {
    int mode = it % 4;
    for (int i = 0; i < N; i++) {
      uint16_t *r[3] = {r0, r1, r2};
      for (int k = 0; k < 3; k++) {
        uint64_t x = rnd();
        r[k][i] = mode == 0 ? (uint16_t)x : mode == 1 ? (uint16_t)(0xffff - (x & 0x3ff))
                : mode == 2 ? (uint16_t)((x & 0xff) << 8 | (x >> 8 & 3) * 0x55) : (uint16_t)(x & 0x7ff);
      }
    }
    const uint16_t *src[3] = {r0, r1, r2};
    int len = rnd() % (N + 1);
    memset(d0, 0xa5, sizeof d0); memset(d1, 0xa5, sizeof d1);
    vline3_orig(src, 0, 0, d0, len); vline3(src, 0, 0, d1, len);
    runs++;
    if (memcmp(d0, d1, sizeof d0)) { if (bad++ < 5) printf("mismatch it=%d len=%d\n", it, len); }
  }
  printf("vline3: %ld runs, %ld mismatches\n", runs, bad);
  return bad != 0;
}
