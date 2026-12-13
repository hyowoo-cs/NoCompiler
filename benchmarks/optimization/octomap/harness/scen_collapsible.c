// Scenarios for llvm-mca path traces of isNodeCollapsible: argv[1] = 0 collapsible (8 leaf children, equal
// values: the full path, taken before every prune), 1 value of child 3 differs, 2 node without children.
#include <stdlib.h>
typedef struct Node { struct Node** children; float value; } Node;
int isNodeCollapsible(void* self, const Node* n);
int cand_isNodeCollapsible(void* self, const Node* n);
int main(int argc, char** argv) {
  static Node c[8]; static Node* a[8]; Node n = {a, 0};
  for (int i = 0; i < 8; i++) { c[i].children = 0; c[i].value = 0.85f; a[i] = &c[i]; }
  int k = atoi(argv[1]);
  if (k == 1) c[3].value = -0.4f;
  if (k == 2) n.children = 0;
  return isNodeCollapsible(0, &n) + 2 * cand_isNodeCollapsible(0, &n);
}
