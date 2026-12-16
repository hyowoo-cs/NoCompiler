# out[i] = -in[i] and out[i] = |in[i]| (binary32), one element per iteration (fp_vneg_r.s: the
# same as .4s vector loops counting n >> 2, CMSIS-DSP's ARM_MATH_NEON shape).
	.text
	.globl negf
	.p2align 2
	.type negf,@function
negf:
    cbz  w2, 2f
1:  ldr  s0, [x0], #4
    subs w2, w2, #1
    fneg s0, s0
    str  s0, [x1], #4
    b.ne 1b
2:  ret
	.size negf, .-negf

	.globl absf
	.p2align 2
	.type absf,@function
absf:
    cbz  w2, 2f
1:  ldr  s0, [x0], #4
    subs w2, w2, #1
    fabs s0, s0
    str  s0, [x1], #4
    b.ne 1b
2:  ret
	.size absf, .-absf
