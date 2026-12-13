/* B1 reproducer: a task struct holding pointers; without restrict the compiler reloads t->in / t->out
   after every store. */
typedef unsigned char uint8_t;
struct task { int n; uint8_t *in; uint8_t *out; };
void inc(struct task *t) {
  for (int i = 0; i < t->n; i++) t->out[i] = t->in[i] + 1;
}
