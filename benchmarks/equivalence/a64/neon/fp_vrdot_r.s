# *out = sum x[i]·y[i] (binary32) as clang -O2 -ffast-math vectorizes it (fp_vdot_l.s: one
# element per iteration): a .2s loop (fmla) over n & ~1 elements, its lanes added (faddp), a
# scalar remainder (fmadd) entered also when n = 1, with 32-bit counters.
	.text
	.globl dotrem
	.p2align 2
	.type dotrem,@function
dotrem:
    cbz   w2, 5f
    subs  w8, w2, #1
    b.eq  6f
    add   x10, x8, #1
    movi  d0, #0000000000000000
    and   x11, x10, #0x1fffffffe
    lsl   x9, x11, #2
    sub   w2, w2, w11
    add   x8, x0, x9
    add   x9, x1, x9
    mov   x12, x11
3:  ldr   d1, [x0], #8
    ldr   d2, [x1], #8
    subs  x12, x12, #2
    fmla  v0.2s, v2.2s, v1.2s
    b.ne  3b
    faddp s0, v0.2s
    cmp   x10, x11
    b.ne  7f
    b     8f
5:  movi  d0, #0000000000000000
    str   s0, [x3]
    ret
6:  movi  d0, #0000000000000000
    mov   x8, x0
    mov   x9, x1
7:  ldr   s1, [x8], #4
    ldr   s2, [x9], #4
    subs  w2, w2, #1
    fmadd s0, s2, s1, s0
    b.ne  7b
8:  str   s0, [x3]
    ret
	.size dotrem, .-dotrem

# the remainder subtracts its products (fmsub): rejected
	.globl dotrembad
	.p2align 2
	.type dotrembad,@function
dotrembad:
    cbz   w2, 5f
    subs  w8, w2, #1
    b.eq  6f
    add   x10, x8, #1
    movi  d0, #0000000000000000
    and   x11, x10, #0x1fffffffe
    lsl   x9, x11, #2
    sub   w2, w2, w11
    add   x8, x0, x9
    add   x9, x1, x9
    mov   x12, x11
3:  ldr   d1, [x0], #8
    ldr   d2, [x1], #8
    subs  x12, x12, #2
    fmla  v0.2s, v2.2s, v1.2s
    b.ne  3b
    faddp s0, v0.2s
    cmp   x10, x11
    b.ne  7f
    b     8f
5:  movi  d0, #0000000000000000
    str   s0, [x3]
    ret
6:  movi  d0, #0000000000000000
    mov   x8, x0
    mov   x9, x1
7:  ldr   s1, [x8], #4
    ldr   s2, [x9], #4
    subs  w2, w2, #1
    fmsub s0, s2, s1, s0
    b.ne  7b
8:  str   s0, [x3]
    ret
	.size dotrembad, .-dotrembad

# dotrem4: a .4s loop over n & ~3 elements (clang -O2 -ffast-math, vector width 4), its four
# lanes added by faddp v0.4s then faddp s0, the scalar remainder entered also for n < 4
	.globl dotrem4
	.p2align 2
	.type dotrem4,@function
dotrem4:
    movi  d0, #0000000000000000
    cbz   w2, 7f
    sub   w8, w2, #1
    cmp   w8, #3
    b.hs  3f
    mov   x8, x0
    mov   x9, x1
    b     6f
3:  add   x10, x8, #1
    and   x11, x10, #0x1fffffffc
    lsl   x9, x11, #2
    sub   w2, w2, w11
    movi  v0.2d, #0000000000000000
    add   x8, x0, x9
    add   x9, x1, x9
    mov   x12, x11
4:  ldr   q1, [x0], #16
    ldr   q2, [x1], #16
    subs  x12, x12, #4
    fmla  v0.4s, v2.4s, v1.4s
    b.ne  4b
    faddp v0.4s, v0.4s, v0.4s
    cmp   x10, x11
    faddp s0, v0.2s
    b.eq  7f
6:  ldr   s1, [x8], #4
    ldr   s2, [x9], #4
    subs  w2, w2, #1
    fmadd s0, s2, s1, s0
    b.ne  6b
7:  str   s0, [x3]
    ret
	.size dotrem4, .-dotrem4
