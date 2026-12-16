# fp_voff_l.s:offs as clang -O2 vectorizes it: the scalar input broadcast (dup v1.2s, v0.s[0])
# before a .2s loop, a scalar remainder entered also for n = 1 or overlapping arrays.
# offsbad: the vector loop adds the input's lane 1 of v0 (not the input) - rejected.
	.text
	.globl offsv
	.p2align 2
	.type offsv,@function
offsv:
    cbz   w2, 8f
    sub   w8, w2, #1
    cbz   w8, 6f
    sub   x9, x1, x0
    cmp   x9, #16
    b.lo  6f
    add   x10, x8, #1
    dup   v1.2s, v0.s[0]
    and   x11, x10, #0x1fffffffe
    lsl   x9, x11, #2
    sub   w2, w2, w11
    add   x8, x0, x9
    add   x9, x1, x9
    mov   x12, x11
4:  ldr   d2, [x0], #8
    subs  x12, x12, #2
    fadd  v2.2s, v2.2s, v1.2s
    str   d2, [x1], #8
    b.ne  4b
    cmp   x10, x11
    b.ne  7f
    b     8f
6:  mov   x8, x0
    mov   x9, x1
7:  ldr   s1, [x8], #4
    subs  w2, w2, #1
    fadd  s1, s1, s0
    str   s1, [x9], #4
    b.ne  7b
8:  ret
	.size offsv, .-offsv

	.globl offsbad
	.p2align 2
	.type offsbad,@function
offsbad:
    cbz   w2, 8f
    sub   w8, w2, #1
    cbz   w8, 6f
    sub   x9, x1, x0
    cmp   x9, #16
    b.lo  6f
    add   x10, x8, #1
    dup   v1.2s, v0.s[1]
    and   x11, x10, #0x1fffffffe
    lsl   x9, x11, #2
    sub   w2, w2, w11
    add   x8, x0, x9
    add   x9, x1, x9
    mov   x12, x11
4:  ldr   d2, [x0], #8
    subs  x12, x12, #2
    fadd  v2.2s, v2.2s, v1.2s
    str   d2, [x1], #8
    b.ne  4b
    cmp   x10, x11
    b.ne  7f
    b     8f
6:  mov   x8, x0
    mov   x9, x1
7:  ldr   s1, [x8], #4
    subs  w2, w2, #1
    fadd  s1, s1, s0
    str   s1, [x9], #4
    b.ne  7b
8:  ret
	.size offsbad, .-offsbad
