// llvm-mca path scenario for getAverageChildColor: argv[1] = number of present, coloured children (first k).
#include <stdlib.h>
#include <stdint.h>
typedef struct N { struct N** children; float v; uint8_t r, g, b, pad; } N;
uint32_t getAverageChildColor(const N*);
uint32_t cand_getAverageChildColor(const N*);
int main(int argc, char** argv) {
  static N c[8]; static N* a[8]; N n = {a, 0};
  int k = atoi(argv[1]);
  for (int i = 0; i < 8; i++) { c[i].r = 10 * i; c[i].g = 200 - i; c[i].b = 3 * i; a[i] = i < k ? &c[i] : 0; }
  return (int)(getAverageChildColor(&n) + cand_getAverageChildColor(&n));
}
