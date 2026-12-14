#include <lean/lean.h>
#include <stdio.h>
lean_object* lp_nocompiler_NoCompiler_UOp_ctorIdx(uint8_t);
lean_object* lp_nocompiler_NoCompiler_RWOp_ctorIdx(uint8_t);
lean_object* lp_nocompiler_NoCompiler_ROp_ctorIdx(uint8_t);
uint8_t lp_nocompiler_NoCompiler_instDecidableEqUOp(uint8_t, uint8_t);
uint8_t lp_nocompiler_NoCompiler_instDecidableEqRWOp(uint8_t, uint8_t);
uint8_t lp_nocompiler_NoCompiler_instDecidableEqROp(uint8_t, uint8_t);
int main(){unsigned long h=0;
 for(int a=0;a<256;a++){h=h*31+(long)lp_nocompiler_NoCompiler_UOp_ctorIdx(a);h=h*31+(long)lp_nocompiler_NoCompiler_RWOp_ctorIdx(a);h=h*31+(long)lp_nocompiler_NoCompiler_ROp_ctorIdx(a);}
 for(int a=0;a<256;a++)for(int b=0;b<256;b++){h=h*7+lp_nocompiler_NoCompiler_instDecidableEqUOp(a,b);h=h*7+lp_nocompiler_NoCompiler_instDecidableEqRWOp(a,b);h=h*7+lp_nocompiler_NoCompiler_instDecidableEqROp(a,b);}
 printf("hash %lx\n",h);}
