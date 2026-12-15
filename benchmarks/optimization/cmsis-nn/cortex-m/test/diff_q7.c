typedef signed char i8; typedef short i16; typedef unsigned u32;
void q7_o(const i8 *, i16 *, u32, int); void q7_c(const i8 *, i16 *, u32, int);
static long sys(long n, long a, long b, long c) { register long r0 __asm__("r0") = a, r1 __asm__("r1") = b, r2 __asm__("r2") = c, r7 __asm__("r7") = n;
  __asm__ volatile("svc 0" : "+r"(r0) : "r"(r1), "r"(r2), "r"(r7) : "memory"); return r0; }
static u32 s = 12345; static u32 rnd(void) { s = s * 1664525u + 1013904223u; return s >> 8; }
static i8 A[600]; static i16 O1[600], O2[600];
static void put(const char *m) { int n = 0; while (m[n]) n++; sys(4, 1, (long)m, n); }
void _start(void) {
  int bad = 0;
  for (int it = 0; it < 4000; it++) {
    u32 n = rnd() % 512; int off = (int)(rnd() % 65536) - 32768; int sa = rnd() % 4;
    for (u32 i = 0; i < n + 8; i++) A[i] = rnd();
    for (int i = 0; i < 600; i++) O1[i] = O2[i] = 0x5a5a;
    q7_o(A + sa, O1 + 1, n, off); q7_c(A + sa, O2 + 1, n, off);
    for (int i = 0; i < 600; i++) bad |= O1[i] != O2[i];
  }
  put(bad ? "MISMATCH\n" : "all equal\n");
  sys(1, bad, 0, 0);
}
