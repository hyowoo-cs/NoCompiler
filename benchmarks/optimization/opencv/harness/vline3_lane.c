// Exhaustive lane identity for vlineSmooth3N121<uint8_t>: for all p = s0+s2 in [0, 2*65535], b in [0, 65535]:
// min((p + 2b + 512) >> 10, 255) == min((((p >> 1) + b) >> 1) + 128) >> 8, 255)   (uhadd twice, uqrshrn #8)
#include <stdio.h>
int main(void) {
  long bad = 0;
  for (unsigned p = 0; p <= 2 * 65535u; p++)
    for (unsigned b = 0; b <= 65535u; b++) {
      unsigned o = (p + 2 * b + 512) >> 10; o = o > 255 ? 255 : o;
      unsigned v = ((p >> 1) + b) >> 1, c = (v + 128) >> 8; c = c > 255 ? 255 : c;
      bad += o != c;
    }
  printf("lane identity: %ld mismatches\n", bad);
  return bad != 0;
}
