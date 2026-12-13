/* merge_ref.c: the merges of nav2_costmap_2d 1.3.14 costmap_layer.cpp as C (same names), to check the
   extracted .s against the source: build merge_diff.c with this file instead of the orig/ .s files, compare outputs. */
typedef struct { unsigned char *data; unsigned sx, sy; } Master;
#define LAYER(self) (*(unsigned char **)((char *)(self) + 272))
#define ENABLED(self) (((unsigned char *)(self))[137] & 1)
void updateWithMax(void *self, Master *m, int min_i, int min_j, int max_i, int max_j) {
  if (!ENABLED(self)) return;
  unsigned char *master = m->data; unsigned span = m->sx;
  for (int j = min_j; j < max_j; j++) {
    unsigned it = j * span + min_i;
    for (int i = min_i; i < max_i; i++, it++) {
      unsigned char *c = LAYER(self);
      if (c[it] == 255) continue;
      unsigned char old = master[it];
      if (old == 255 || old < c[it]) master[it] = c[it];
    }
  }
}
void updateWithMaxWithoutUnknownOverwrite(void *self, Master *m, int min_i, int min_j, int max_i, int max_j) {
  if (!ENABLED(self)) return;
  unsigned char *master = m->data; unsigned span = m->sx;
  for (int j = min_j; j < max_j; j++) {
    unsigned it = j * span + min_i;
    for (int i = min_i; i < max_i; i++, it++) {
      unsigned char *c = LAYER(self);
      if (c[it] == 255) continue;
      unsigned char old = master[it];
      if (old != 255 && old < c[it]) master[it] = c[it];
    }
  }
}
void updateWithOverwrite(void *self, Master *m, int min_i, int min_j, int max_i, int max_j) {
  if (!ENABLED(self)) return;
  unsigned char *master = m->data; unsigned span = m->sx;
  for (int j = min_j; j < max_j; j++) {
    unsigned it = span * j + min_i;
    for (int i = min_i; i < max_i; i++, it++) {
      unsigned char *c = LAYER(self);
      if (c[it] != 255) master[it] = c[it];
    }
  }
}
void updateWithAddition(void *self, Master *m, int min_i, int min_j, int max_i, int max_j) {
  if (!ENABLED(self)) return;
  unsigned char *master = m->data; unsigned span = m->sx;
  for (int j = min_j; j < max_j; j++) {
    unsigned it = j * span + min_i;
    for (int i = min_i; i < max_i; i++, it++) {
      unsigned char *c = LAYER(self);
      if (c[it] == 255) continue;
      unsigned char old = master[it];
      if (old == 255) master[it] = c[it];
      else { int sum = old + c[it]; master[it] = sum >= 253 ? 252 : sum; }
    }
  }
}
