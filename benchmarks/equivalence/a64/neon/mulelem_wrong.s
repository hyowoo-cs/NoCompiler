// Hand-written by-element NEON for mulelem.c (see there).
	.text
	.globl	mix2
	.p2align	2
mix2:
	ldr	s3, [x3]
	ldr	q0, [x1]
	ldr	q1, [x2]
	mul	v4.8h, v0.8h, v3.h[0]
	mls	v4.8h, v1.8h, v3.h[2]
	str	q4, [x0]
	ret

	.globl	mla16
	.p2align	2
mla16:
	ldr	h3, [x2]
	ldr	d1, [x1]
	ldr	d0, [x0]
	mla	v0.4h, v1.4h, v3.h[0]
	str	d0, [x0]
	ret

	.globl	mla32
	.p2align	2
mla32:
	ldr	s3, [x2]
	ldr	q1, [x1]
	ldr	q0, [x0]
	mla	v0.4s, v1.4s, v3.s[0]
	str	q0, [x0]
	ret

	.globl	wmix
	.p2align	2
wmix:
	ldr	s3, [x3]
	ldr	q0, [x1]
	ldr	q1, [x2]
	ldp	q4, q5, [x0]
	umlal	v4.4s, v0.4h, v3.h[0]
	umlal2	v5.4s, v0.8h, v3.h[0]
	umlsl	v4.4s, v1.4h, v3.h[1]
	umlsl2	v5.4s, v1.8h, v3.h[1]
	stp	q4, q5, [x0]
	ret

	.globl	swmix16
	.p2align	2
swmix16:
	ldr	h3, [x2]
	ldr	q0, [x1]
	ldp	q4, q5, [x0]
	umlal	v4.4s, v0.4h, v3.h[0]
	umlal2	v5.4s, v0.8h, v3.h[0]
	stp	q4, q5, [x0]
	ret

	.globl	swmix
	.p2align	2
swmix:
	ldr	d3, [x3]
	ldr	q0, [x1]
	ldr	q1, [x2]
	smull	v4.2d, v0.2s, v3.s[1]
	smull2	v5.2d, v0.4s, v3.s[1]
	smlsl	v4.2d, v1.2s, v3.s[0]
	smlsl2	v5.2d, v1.4s, v3.s[0]
	stp	q4, q5, [x0]
	ret
