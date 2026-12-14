	// accumulator updates with a factor (error recurrence, step 4c): Horner's rule
	// s = s * x + c[i] (x in d0, |x| <= 1), fmul; fadd against fmadd (horner_r) and against
	// fmadd with the factor first (smooth_r: a * s + x[i], exponential smoothing); a wrong
	// factor (horner_w: s + c[i])
	.text
	.globl	horner_l
	.p2align	2
horner_l:
	movi	d1, #0000000000000000
	cmp	x2, #1
	b.lt	2f
1:
	ldr	d2, [x1], #8
	subs	x2, x2, #1
	fmul	d1, d1, d0
	fadd	d1, d1, d2
	b.ne	1b
2:
	str	d1, [x0]
	ret
	.globl	horner_r
	.p2align	2
horner_r:
	movi	d1, #0000000000000000
	cmp	x2, #1
	b.lt	2f
1:
	ldr	d2, [x1], #8
	subs	x2, x2, #1
	fmadd	d1, d1, d0, d2
	b.ne	1b
2:
	str	d1, [x0]
	ret
	.globl	horner_w
	.p2align	2
horner_w:
	movi	d1, #0000000000000000
	cmp	x2, #1
	b.lt	2f
1:
	ldr	d2, [x1], #8
	subs	x2, x2, #1
	fadd	d1, d1, d2
	b.ne	1b
2:
	str	d1, [x0]
	ret
	.globl	smooth_r
	.p2align	2
smooth_r:
	movi	d1, #0000000000000000
	cmp	x2, #1
	b.lt	2f
1:
	ldr	d2, [x1], #8
	subs	x2, x2, #1
	fmadd	d1, d0, d1, d2
	b.ne	1b
2:
	str	d1, [x0]
	ret
