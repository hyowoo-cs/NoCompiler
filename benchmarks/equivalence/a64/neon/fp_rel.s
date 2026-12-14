// Hand-written pairs for the relational error bound (`--approx`, Rel/Approx/Diff.lean): each
// `_l` against its `_r`, result in d0, inputs d0..d2.
	.text
	// (a + b) - b against a: same exact value once equal monomials merge
	.globl	cancel_l
	.p2align	2
cancel_l:
	fadd	d2, d0, d1
	fsub	d0, d2, d1
	ret
	.globl	cancel_r
	.p2align	2
cancel_r:
	ret

	// (1 - x) * y against y - x*y (fmsub): with x in [0, 1], 1 - x is in [0, 1], not [0, 2]
	.globl	omx_l
	.p2align	2
omx_l:
	fmov	d2, #1.0
	fsub	d2, d2, d0
	fmul	d0, d2, d1
	ret
	.globl	omx_r
	.p2align	2
omx_r:
	fmsub	d0, d0, d1, d1
	ret

	// p = a*b on both sides, then p*c + p (two roundings) against fma(p, c, p): p's rounding
	// is shared, counted once
	.globl	shared_l
	.p2align	2
shared_l:
	fmul	d3, d0, d1
	fmul	d4, d3, d2
	fadd	d0, d4, d3
	ret
	.globl	shared_r
	.p2align	2
shared_r:
	fmul	d3, d0, d1
	fmadd	d0, d3, d2, d3
	ret

	// 1 + x + x*x/2 against 1 + x: different exact values, |difference| = x*x/2 at most
	// 2^-21 for x in [0, 2^-10] (the algorithmic error, bounded over the leaves' ranges)
	.globl	taylor_l
	.p2align	2
taylor_l:
	fmov	d1, #1.0
	fmov	d2, #0.5
	fmul	d3, d0, d0
	fmul	d3, d3, d2
	fadd	d4, d1, d0
	fadd	d0, d4, d3
	ret
	.globl	taylor_r
	.p2align	2
taylor_r:
	fmov	d1, #1.0
	fadd	d0, d1, d0
	ret

	// FNEG (exact): (-a)*c against -(a*c)
	.globl	neg_l
	.p2align	2
neg_l:
	fneg	d1, d0
	fmul	d0, d1, d2
	ret
	.globl	neg_r
	.p2align	2
neg_r:
	fmul	d3, d0, d2
	fneg	d0, d3
	ret

	// FABS: |a - b| against |b - a| (||x| - |y|| <= |x + y|), and |a*b + c| against
	// |fma(a, b, c)| (<= |x - y|)
	.globl	absd_l
	.p2align	2
absd_l:
	fsub	d2, d0, d1
	fabs	d0, d2
	ret
	.globl	absd_r
	.p2align	2
absd_r:
	fsub	d2, d1, d0
	fabs	d0, d2
	ret
	.globl	absf_l
	.p2align	2
absf_l:
	fmul	d3, d0, d1
	fadd	d3, d3, d2
	fabs	d0, d3
	ret
	.globl	absf_r
	.p2align	2
absf_r:
	fmadd	d3, d0, d1, d2
	fabs	d0, d3
	ret

	// FDIV by the same denominator: (a + b)/c against (b + a)/c, and (a*b + c)/d against
	// fma(a, b, c)/d (|n1/d - n2/d| <= |n1 - n2| / min |d|); the denominator's range must
	// exclude 0
	.globl	divs_l
	.p2align	2
divs_l:
	fadd	d3, d0, d1
	fdiv	d0, d3, d2
	ret
	.globl	divs_r
	.p2align	2
divs_r:
	fadd	d3, d1, d0
	fdiv	d0, d3, d2
	ret
	.globl	divf_l
	.p2align	2
divf_l:
	fmul	d4, d0, d1
	fadd	d4, d4, d2
	fdiv	d0, d4, d3
	ret
	.globl	divf_r
	.p2align	2
divf_r:
	fmadd	d4, d0, d1, d2
	fdiv	d0, d4, d3
	ret

	// FSQRT on both sides: sqrt(a*b + c) against sqrt(fma(a, b, c)) (|sqrt x1 - sqrt x2| <=
	// |x1 - x2| / (2s) for x1, x2 >= s^2); the operand's range must stay above 0
	.globl	sqrtf_l
	.p2align	2
sqrtf_l:
	fmul	d3, d0, d1
	fadd	d3, d3, d2
	fsqrt	d0, d3
	ret
	.globl	sqrtf_r
	.p2align	2
sqrtf_r:
	fmadd	d3, d0, d1, d2
	fsqrt	d0, d3
	ret

	// FCVT, mixed precision: a*b + c in double against the inputs converted to single, fma in
	// single, the result converted back (the conversions' and the single roundings' errors)
	.globl	mixf_l
	.p2align	2
mixf_l:
	fmul	d3, d0, d1
	fadd	d0, d3, d2
	ret
	.globl	mixf_r
	.p2align	2
mixf_r:
	fcvt	s0, d0
	fcvt	s1, d1
	fcvt	s2, d2
	fmadd	s3, s0, s1, s2
	fcvt	d0, s3
	ret
