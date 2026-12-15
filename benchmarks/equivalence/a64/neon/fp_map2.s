	// map loops with two elements per iteration (step 4a): fma3 unrolled by 2 (ldp/stp), with
	// fmla v.2d, sqadd in place unrolled by 2, and fma3 with its two stores swapped (wrong)
	.text
	.globl	fma3u
	.p2align	2
fma3u:
	cmp	x4, #1
	b.lt	2f
1:
	ldp	d0, d3, [x1], #16
	ldp	d1, d4, [x2], #16
	ldp	d2, d5, [x3], #16
	subs	x4, x4, #2
	fmadd	d0, d0, d1, d2
	fmadd	d3, d3, d4, d5
	stp	d0, d3, [x0], #16
	b.ne	1b
2:
	ret
	.globl	fma3v
	.p2align	2
fma3v:
	cmp	x4, #1
	b.lt	2f
1:
	ldr	q0, [x1], #16
	ldr	q1, [x2], #16
	ldr	q2, [x3], #16
	subs	x4, x4, #2
	fmla	v2.2d, v0.2d, v1.2d
	str	q2, [x0], #16
	b.ne	1b
2:
	ret
	.globl	sqaddu
	.p2align	2
sqaddu:
	cmp	x2, #1
	b.lt	2f
1:
	ldp	d0, d2, [x1], #16
	ldp	d1, d3, [x0]
	subs	x2, x2, #2
	fmadd	d0, d0, d0, d1
	fmadd	d2, d2, d2, d3
	stp	d0, d2, [x0], #16
	b.ne	1b
2:
	ret
	.globl	fma3swap
	.p2align	2
fma3swap:
	cmp	x4, #1
	b.lt	2f
1:
	ldp	d0, d3, [x1], #16
	ldp	d1, d4, [x2], #16
	ldp	d2, d5, [x3], #16
	subs	x4, x4, #2
	fmadd	d0, d0, d1, d2
	fmadd	d3, d3, d4, d5
	stp	d3, d0, [x0], #16
	b.ne	1b
2:
	ret
