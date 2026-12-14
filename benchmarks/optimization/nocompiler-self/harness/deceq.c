// instDecidableEqTm.decEq on a mix of terms like the checker's atoms: every ordered pair of a list of
// variables, literals, loads, sums and stores (mostly different constructors, some equal terms).
// Prints how many pairs are equal and a hash of the results; argv[1] = rounds.
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
uint8_t lp_nocompiler_NoCompiler_Rel_instDecidableEqTm_decEq(lean_object*, lean_object*);
static lean_object* c1(unsigned t, lean_object* a){lean_object*o=lean_alloc_ctor(t,1,0);lean_ctor_set(o,0,a);return o;}
static lean_object* c2b(unsigned t, uint8_t op, lean_object* a, lean_object* b){
  lean_object*o=lean_alloc_ctor(t,2,1);lean_ctor_set(o,0,a);lean_ctor_set(o,1,b);lean_ctor_set_uint8(o,2*sizeof(void*),op);return o;}
static lean_object* var(size_t i){return c1(0,lean_box(i));}
static lean_object* lit(size_t w){return c1(2,lean_box(w));}
static lean_object* mvar(size_t j){return c1(15,lean_box(j));}
static lean_object* add(lean_object*a,lean_object*b){return c2b(3,0,a,b);}
static lean_object* ldb(lean_object*m,lean_object*a){return c2b(8,0,m,a);}
static lean_object* st(lean_object*m,lean_object*a,lean_object*v){
  lean_object*o=lean_alloc_ctor(16,4,0);lean_ctor_set(o,0,lean_box(8));lean_ctor_set(o,1,m);
  lean_ctor_set(o,2,a);lean_ctor_set(o,3,v);return o;}
int main(int argc,char**argv){
  lean_initialize_runtime_module();
  int rounds=argc>1?atoi(argv[1]):1;
  lean_object* ts[40]; int n=0;
  for(int i=0;i<8;i++) ts[n++]=var(i*3);
  for(int i=0;i<8;i++) ts[n++]=lit(i*7+1);
  for(int i=0;i<6;i++) ts[n++]=add(var(31),lit(8*i));
  for(int i=0;i<6;i++) ts[n++]=ldb(mvar(0),add(var(31),lit(8*i)));
  for(int i=0;i<4;i++) ts[n++]=st(mvar(0),add(var(31),lit(16*i)),var(19+i));
  for(int i=0;i<4;i++) ts[n++]=mvar(i);
  ts[n++]=var(0); ts[n++]=add(var(31),lit(8)); ts[n++]=ldb(mvar(0),add(var(31),lit(8)));
  unsigned long eq=0,h=0;
  for(int r=0;r<rounds;r++) for(int i=0;i<n;i++) for(int j=0;j<n;j++){
    lean_inc(ts[i]); lean_inc(ts[j]);
    uint8_t b=lp_nocompiler_NoCompiler_Rel_instDecidableEqTm_decEq(ts[i],ts[j]);
    eq+=b; h=h*31+b+i;
  }
  printf("terms %d pairs %d equal %lu hash %lx\n",n,n*n*rounds,eq,h);
}
