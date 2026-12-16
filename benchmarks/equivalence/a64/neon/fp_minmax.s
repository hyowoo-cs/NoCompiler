// FMAX/FMIN pairs (`--approx`, Rel/Approx/Diff.lean: mmRange, mmCongr): each `_l` against its `_r`,
// result in d0, inputs d0..d2.
	.text
	// relu(a*b + c) against relu(fma(a, b, c)): |max(x, 0) - max(y, 0)| <= |x - y|
	.globl	relu_l
	.p2align	2
relu_l:
	fmul	d0, d0, d1
	fadd	d0, d0, d2
	movi	d1, #0
	fmax	d0, d0, d1
	ret
	.globl	relu_r
	.p2align	2
relu_r:
	fmadd	d0, d0, d1, d2
	movi	d1, #0
	fmax	d0, d0, d1
	ret
	// the same with FMIN on the right (negative control)
	.globl	relumin_r
	.p2align	2
relumin_r:
	fmadd	d0, d0, d1, d2
	movi	d1, #0
	fmin	d0, d0, d1
	ret

	// min(a + b, 1) against min(b + a, 1) (FMINNM)
	.globl	clamp_l
	.p2align	2
clamp_l:
	fadd	d0, d0, d1
	fmov	d2, #1.0
	fminnm	d0, d0, d2
	ret
	.globl	clamp_r
	.p2align	2
clamp_r:
	fadd	d0, d1, d0
	fmov	d2, #1.0
	fminnm	d0, d0, d2
	ret

	// (a + b) / max(c, 0.5) against (b + a) / max(c, 0.5): the denominator's range [0.5, 1]
	// comes from FMAX (c in [-1, 1])
	.globl	safediv_l
	.p2align	2
safediv_l:
	fmov	d3, #0.5
	fmax	d2, d2, d3
	fadd	d0, d0, d1
	fdiv	d0, d0, d2
	ret
	.globl	safediv_r
	.p2align	2
safediv_r:
	fmov	d3, #0.5
	fmax	d2, d2, d3
	fadd	d0, d1, d0
	fdiv	d0, d0, d2
	ret
