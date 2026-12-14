// All six ctorIdx variants (unboxed and ___boxed) of ROp, RWOp and UOp on every 8-bit tag.
#include <lean/lean.h>
#include <stdio.h>
#define D(T) lean_object* lp_nocompiler_NoCompiler_##T##_ctorIdx(uint8_t); \
             lean_object* lp_nocompiler_NoCompiler_##T##_ctorIdx___boxed(lean_object*);
D(ROp) D(RWOp) D(UOp)
int main(void) {
  unsigned long h = 0;
  for (int a = 0; a < 256; a++) {
#define S(T) h = h * 31 + (unsigned long)lp_nocompiler_NoCompiler_##T##_ctorIdx(a); \
             h = h * 31 + (unsigned long)lp_nocompiler_NoCompiler_##T##_ctorIdx___boxed(lean_box(a));
    S(ROp) S(RWOp) S(UOp)
  }
  printf("hash %lx\n", h);
  return 0;
}
