// llvm-mca path scenario for getMaxChildLogOdds: argv[1] = number of present children (first k of 8).
#include <stdlib.h>
typedef struct N { struct N** children; float v; } N;
float getMaxChildLogOdds(const N*);
float cand_getMaxChildLogOdds(const N*);
int main(int argc, char** argv) {
  static N c[8]; static N* a[8]; N n = {a, 0};
  int k = atoi(argv[1]);
  for (int i = 0; i < 8; i++) { c[i].v = 0.1f * i - 0.3f; a[i] = i < k ? &c[i] : 0; }
  return (int)(getMaxChildLogOdds(&n) + cand_getMaxChildLogOdds(&n));
}
