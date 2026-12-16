# *out = sum x[i]·y[i] (binary32), one element per iteration (fp_vdot_r.s: CMSIS-DSP's
# ARM_MATH_NEON shape).
	.text
	.globl dotf
	.p2align 2
	.type dotf,@function
dotf:
    movi d0, #0
    cbz  w2, 2f
1:  ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    subs w2, w2, #1
    fmul s1, s1, s2
    fadd s0, s0, s1
    b.ne 1b
2:  str  s0, [x3]
    ret
	.size dotf, .-dotf
