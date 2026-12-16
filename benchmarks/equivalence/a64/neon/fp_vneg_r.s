# fp_vneg_l.s as .4s vector loops (vector fneg/fabs, four lanes per iteration, the counter
# n >> 2; with n a multiple of 4 nothing remains). negbad: fabs in place of fneg (rejected).
	.text
	.globl negf
	.p2align 2
	.type negf,@function
negf:
    cmp  w2, #4
    b.lo 2f
    lsr  w8, w2, #2
1:  ldr  q0, [x0], #16
    subs w8, w8, #1
    fneg v0.4s, v0.4s
    str  q0, [x1], #16
    b.ne 1b
2:  ret
	.size negf, .-negf

	.globl absf
	.p2align 2
	.type absf,@function
absf:
    cmp  w2, #4
    b.lo 2f
    lsr  w8, w2, #2
1:  ldr  q0, [x0], #16
    subs w8, w8, #1
    fabs v0.4s, v0.4s
    str  q0, [x1], #16
    b.ne 1b
2:  ret
	.size absf, .-absf

	.globl negbad
	.p2align 2
	.type negbad,@function
negbad:
    cmp  w2, #4
    b.lo 2f
    lsr  w8, w2, #2
1:  ldr  q0, [x0], #16
    subs w8, w8, #1
    fabs v0.4s, v0.4s
    str  q0, [x1], #16
    b.ne 1b
2:  ret
	.size negbad, .-negbad
