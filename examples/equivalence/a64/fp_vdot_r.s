# fp_vdot_l.s as a .4s loop counting n >> 2 (four partial sums), the lanes added after it
# (ext #8, faddp .2s, faddp s: (s0 + s1) + (s2 + s3)), and a straight-line remainder of up
# to three elements (skipped when 4 | n).
	.text
	.globl dotf
	.p2align 2
	.type dotf,@function
dotf:
    movi v0.2d, #0
    mov  x8, x0
    cmp  w2, #4
    b.lo 3f
    lsr  w9, w2, #2
1:  ldr  q1, [x8], #16
    ldr  q2, [x1], #16
    subs w9, w9, #1
    fmul v1.4s, v1.4s, v2.4s
    fadd v0.4s, v0.4s, v1.4s
    b.ne 1b
    ext  v1.16b, v0.16b, v0.16b, #8
    faddp v0.2s, v0.2s, v1.2s
    faddp s0, v0.2s
3:  ands w9, w2, #3
    b.eq 9f
    ldr  s1, [x8]
    ldr  s2, [x1]
    cmp  w9, #1
    fmul s1, s1, s2
    fadd s0, s0, s1
    b.eq 9f
    ldr  s1, [x8, #4]
    ldr  s2, [x1, #4]
    cmp  w9, #2
    fmul s1, s1, s2
    fadd s0, s0, s1
    b.eq 9f
    ldr  s1, [x8, #8]
    ldr  s2, [x1, #8]
    fmul s1, s1, s2
    fadd s0, s0, s1
9:  str  s0, [x3]
    ret
	.size dotf, .-dotf
