/* merge_diff: runs the extracted CostmapLayer merges (the orig/ .s files, symbols updateWith*) against candidates
   (cand_updateWith*, when linked) on random grids and prints an FNV-1a hash of the master grid after each
   case. The grids hold random costs with many 0, 254 (lethal) and 255 (NO_INFORMATION) cells. The windows
   are random (odd widths, at the edges, empty). The PLT accessors the merges call
   (Costmap2D::getCharMap, getSizeInCellsX) are defined here on a fake master. The layer object has
   enabled_ at +137 and costmap_ at +272 (nav2_costmap_2d 1.3.14, from the code).
   usage: merge_diff [CASES]   (diff the output of two builds, or build with -DCAND to compare in-process) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { unsigned char *data; unsigned sx, sy; } Master;
unsigned char *_ZNK15nav2_costmap_2d9Costmap2D10getCharMapEv(const Master *m) { return m->data; }
unsigned _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsXEv(const Master *m) { return m->sx; }
unsigned _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsYEv(const Master *m) { return m->sy; }
typedef void (*Merge)(void *self, Master *m, int, int, int, int);
#define M(n) void n(void *, Master *, int, int, int, int);
M(updateWithMax) M(updateWithMaxWithoutUnknownOverwrite) M(updateWithOverwrite) M(updateWithAddition)
M(updateWithTrueOverwrite)
static const struct { const char *name; Merge f; } fs[] = {
  {"updateWithMax", updateWithMax}, {"updateWithMaxWithoutUnknownOverwrite", updateWithMaxWithoutUnknownOverwrite},
  {"updateWithOverwrite", updateWithOverwrite}, {"updateWithAddition", updateWithAddition},
  {"updateWithTrueOverwrite", updateWithTrueOverwrite}};
#ifdef CAND
CAND
#endif
static uint32_t seed = 1;
static uint32_t rnd(void) { seed = seed * 1103515245u + 12345u; return seed >> 8; }
static unsigned char cell(void) {
  uint32_t r = rnd() % 16;
  return r < 3 ? 255 : r < 5 ? 254 : r < 7 ? 0 : r < 8 ? 253 : (unsigned char)rnd();
}
static uint32_t fnv(const unsigned char *p, size_t n, uint32_t h) { while (n--) { h ^= *p++; h *= 16777619u; } return h; }
int main(int argc, char **argv) {
  int cases = argc > 1 ? atoi(argv[1]) : 300;
  for (unsigned k = 0; k < sizeof fs / sizeof fs[0]; k++) {
    uint32_t h = 2166136261u;
    seed = 1;
    for (int c = 0; c < cases; c++) {
      unsigned sx = 1 + rnd() % 211, sy = 1 + rnd() % 97;
      Master m = {malloc(sx * sy), sx, sy};
      unsigned char *layer = malloc(sx * sy), self[512];
      for (unsigned i = 0; i < sx * sy; i++) { m.data[i] = cell(); layer[i] = cell(); }
      memset(self, 0, sizeof self);
      self[137] = 1;
      memcpy(self + 272, &layer, sizeof layer);
      int x0 = rnd() % (sx + 1), x1 = rnd() % (sx + 1), y0 = rnd() % (sy + 1), y1 = rnd() % (sy + 1);
      if (c % 5 == 0) { x0 = 0; x1 = sx; }
      if (c % 7 == 0) { y0 = 0; y1 = sy; }
      if (x0 > x1) { int t = x0; x0 = x1; x1 = t; }
      if (y0 > y1) { int t = y0; y0 = y1; y1 = t; }
      fs[k].f(self, &m, x0, y0, x1, y1);
      h = fnv(m.data, sx * sy, h);
      free(m.data); free(layer);
    }
    printf("%s fnv=%08x\n", fs[k].name, h);
  }
  return 0;
}
