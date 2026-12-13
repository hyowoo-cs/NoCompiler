// Differential test: original isNodeCollapsible (extracted) vs a candidate, on random node shapes.
// Build: scripts/diff.sh isNodeCollapsible CAND.s   (renames the candidate's symbol to cand_isNodeCollapsible)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct Node { struct Node** children; float value; } Node;
int isNodeCollapsible(void* self, const Node* n);
int cand_isNodeCollapsible(void* self, const Node* n);
static uint64_t s = 88172645463325252ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static float val(void) {
  static const float v[] = {0.0f, -0.0f, 1.5f, -2.0f, 0.4054651f};
  int r = rnd() % 8;
  if (r < 5) return v[r];
  if (r == 5) return __builtin_nanf("");
  union { uint32_t u; float f; } x; x.u = (uint32_t)rnd(); return x.f;
}
static Node pool[1 << 16]; static Node* arr[1 << 16][8]; static int np, na;
static Node* mk(int depth) {
  Node* n = &pool[np++]; memset(n, 0, sizeof *n);
  n->value = val();
  if (depth > 0 && rnd() % 3) {
    Node** a = arr[na++];
    for (int i = 0; i < 8; i++) a[i] = (rnd() % 8) ? mk(depth - 1) : 0;
    n->children = a;
  }
  return n;
}
int main(int argc, char** argv) {
  long iters = argc > 1 ? atol(argv[1]) : 200000, diff = 0, ones = 0;
  for (long it = 0; it < iters; it++) {
    np = na = 0;
    Node* root = mk(2);
    // bias towards collapsible shapes
    if (root->children && rnd() % 2) {
      float v = val(); int mode = rnd() % 4;
      for (int i = 0; i < 8; i++) {
        if (!root->children[i]) root->children[i] = mk(0);
        Node* c = root->children[i];
        c->value = (mode == 0 && rnd() % 16 == 0) ? val() : v;
        if (mode == 1) c->children = 0;
        if (mode == 2 && c->children) for (int j = 0; j < 8; j++) c->children[j] = (rnd() % 32 == 0) ? mk(0) : 0;
        if (mode == 3) c->children = 0;
      }
    }
    int a = isNodeCollapsible(0, root), b = cand_isNodeCollapsible(0, root);
    ones += a;
    if (a != b) { if (diff++ < 5) printf("mismatch it=%ld orig=%d cand=%d\n", it, a, b); }
  }
  printf("%ld runs, %ld collapsible, %ld mismatches\n", iters, ones, diff);
  return diff != 0;
}
