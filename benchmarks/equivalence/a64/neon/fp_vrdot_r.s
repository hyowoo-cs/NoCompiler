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

# dotrem8: as clang -O3 -ffast-math vectorizes it: two .4s accumulators (eight elements per
# iteration, the pointers 16 bytes ahead), added lane by lane (fadd v0.4s, v1.4s, v0.4s) and
# merged by two faddp before the remainder; at the remainder's cut v1 keeps its partial sums
# (its lanes bound to v0's high half, +0 there)
	.globl dotrem8
	.p2align 2
	.type dotrem8,@function
dotrem8:
    movi  d0, #0000000000000000
    cbz   w2, 7f
    sub   w8, w2, #1
    cmp   w8, #7
    b.hs  3f
    mov   x8, x0
    b     6f
3:  add   x9, x8, #1
    add   x11, x1, #16
    and   x10, x9, #0x1fffffff8
    movi  v0.2d, #0000000000000000
    lsl   x12, x10, #2
    movi  v1.2d, #0000000000000000
    sub   w2, w2, w10
    add   x8, x0, x12
    add   x1, x1, x12
    add   x12, x0, #16
    mov   x13, x10
4:  ldp   q2, q3, [x12, #-16]
    add   x12, x12, #32
    subs  x13, x13, #8
    ldp   q4, q5, [x11, #-16]
    add   x11, x11, #32
    fmla  v0.4s, v4.4s, v2.4s
    fmla  v1.4s, v5.4s, v3.4s
    b.ne  4b
    fadd  v0.4s, v1.4s, v0.4s
    cmp   x9, x10
    faddp v0.4s, v0.4s, v0.4s
    faddp s0, v0.2s
    b.eq  7f
6:  ldr   s1, [x8], #4
    ldr   s2, [x1], #4
    subs  w2, w2, #1
    fmadd s0, s2, s1, s0
    b.ne  6b
7:  str   s0, [x3]
    ret
	.size dotrem8, .-dotrem8

# dotu2: as clang -O3 unrolls it without reassociating (eight elements per iteration in CMSIS's
# arm_dot_prod_f32, two here): the products of a .2s fmul added to a scalar accumulator in order,
# lane 1 read with `mov s2, v1.s[1]` (scalar dup), a scalar remainder after; dotu2bad adds lane 1
# twice
	.globl dotu2
	.p2align 2
	.type dotu2,@function
dotu2:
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
    fmul  v1.2s, v1.2s, v2.2s
    mov   s2, v1.s[1]
    fadd  s0, s0, s1
    fadd  s0, s0, s2
    b.ne  3b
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
    fmul  s1, s1, s2
    fadd  s0, s0, s1
    b.ne  7b
8:  str   s0, [x3]
    ret
	.size dotu2, .-dotu2

	.globl dotu2bad
	.p2align 2
	.type dotu2bad,@function
dotu2bad:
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
    fmul  v1.2s, v1.2s, v2.2s
    mov   s2, v1.s[1]
    fadd  s0, s0, s2
    fadd  s0, s0, s2
    b.ne  3b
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
    fmul  s1, s1, s2
    fadd  s0, s0, s1
    b.ne  7b
8:  str   s0, [x3]
    ret
	.size dotu2bad, .-dotu2bad
