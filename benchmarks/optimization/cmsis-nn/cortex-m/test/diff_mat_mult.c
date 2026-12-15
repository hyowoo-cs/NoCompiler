typedef signed char i8; typedef short i16; typedef int i32; typedef unsigned u32; typedef unsigned short u16;
i8 *mm_o(const i8*, const i16*, u16, const i32*, const i32*, i32, i16, i16, i32, i32, const i32*, i8*);
i8 *mm_c(const i8*, const i16*, u16, const i32*, const i32*, i32, i16, i16, i32, i32, const i32*, i8*);
static long sys(long n, long a, long b, long c) { register long r0 __asm__("r0") = a, r1 __asm__("r1") = b, r2 __asm__("r2") = c, r7 __asm__("r7") = n;
  __asm__ volatile("svc 0" : "+r"(r0) : "r"(r1), "r"(r2), "r"(r7) : "memory"); return r0; }
static u32 s = 12345; static u32 rnd(void) { s = s * 1664525u + 1013904223u; return s >> 8; }
static i8 A[64 * 80]; static i16 B[2 * 80]; static i32 sh[64], mu[64], bi[64]; static i8 O1[200], O2[200];
static void put(const char *m) { int n = 0; while (m[n]) n++; sys(4, 1, (long)m, n); }
void _start(void) {
  int bad = 0, runs = 0;
  for (int it = 0; it < 4000; it++) {
    int ch = 2 * (1 + rnd() % 20) + (rnd() % 4 == 0); int col = 1 + rnd() % 70; int acol = col + (rnd() % 3);
    for (int i = 0; i < ch * col; i++) A[i] = rnd();
    for (int i = 0; i < 2 * acol; i++) B[i] = (i16)rnd();
    for (int i = 0; i < ch; i++) { sh[i] = (i32)(rnd() % 20) - 12; mu[i] = (i32)(rnd() | 0x40000000u) & 0x7fffffff; bi[i] = (i32)(rnd() % 100000) - 50000; }
    i32 off = (i32)(rnd() % 256) - 128; i16 lo = -128 + rnd() % 40, hi = 127 - rnd() % 40;
    const i32 *bp = (rnd() % 5) ? bi : 0;
    for (int i = 0; i < 200; i++) O1[i] = O2[i] = 0x5a;
    i8 *r1 = mm_o(A, B, ch, sh, mu, off, lo, hi, col, acol, bp, O1);
    i8 *r2 = mm_c(A, B, ch, sh, mu, off, lo, hi, col, acol, bp, O2);
    int d = (r1 - O1) != (r2 - O2);
    for (int i = 0; i < 200; i++) d |= O1[i] != O2[i];
    bad += d; runs++;
  }
  put(bad ? "MISMATCH\n" : "all equal\n");
  sys(1, bad, 0, 0);
}
