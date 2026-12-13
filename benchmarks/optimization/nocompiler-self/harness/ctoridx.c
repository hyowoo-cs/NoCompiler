#include <lean/lean.h>
#include <stdio.h>
lean_object* lp_nocompiler_NoCompiler_ROp_ctorIdx(uint8_t);
int main(){unsigned long h=0;for(int a=0;a<256;a++){long v=(long)lean_unbox(lp_nocompiler_NoCompiler_ROp_ctorIdx(a));h=h*31+v;if(a<31||a==255)printf("%d:%ld ",a,v);}printf("\nhash %lx\n",h);}
