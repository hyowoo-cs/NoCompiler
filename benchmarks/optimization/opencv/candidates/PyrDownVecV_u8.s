	.text
	.globl	PyrDownVecV_u8
	.p2align	2
	.type	PyrDownVecV_u8,@function
PyrDownVecV_u8:
	ldp	x12, x11, [x0]
	subs	w13, w2, #16
	ldp	x10, x9, [x0, #16]
	ldr	x8, [x0, #32]
	b.ge	.L1c
	mov	w0, wzr
	b	.Lfc
.L1c:
	mov	x0, xzr
	add	x14, x12, #32
	add	x15, x8, #32
	add	x16, x11, #32
	add	x17, x10, #32
	add	x18, x9, #32
.L34:
	ldp	q0, q2, [x14, #-32]
	ldp	q3, q7, [x17, #-32]
	ldp	q4, q5, [x16, #-32]
	sqxtn	v1.4h, v0.4s
	ldp	q16, q17, [x15, #-32]
	sqxtn	v0.4h, v3.4s
	ldp	q6, q3, [x18, #-32]
	sqxtn	v4.4h, v4.4s
	sqxtn	v16.4h, v16.4s
	sqxtn	v6.4h, v6.4s
	sqxtn2	v1.8h, v2.4s
	sqxtn2	v0.8h, v7.4s
	ldp	q19, q7, [x18], #64
	sqxtn2	v4.8h, v5.4s
	sqxtn2	v16.8h, v17.4s
	sqxtn2	v6.8h, v3.4s
	ldp	q18, q3, [x16], #64
	ldp	q2, q20, [x14], #64
	ldp	q17, q21, [x17], #64
	sqxtn	v5.4h, v18.4s
	sqxtn	v18.4h, v19.4s
	uqadd	v4.8h, v4.8h, v6.8h
	ldp	q19, q22, [x15], #64
	sqxtn	v2.4h, v2.4s
	sqxtn	v17.4h, v17.4s
	uqadd	v1.8h, v1.8h, v16.8h
	sqxtn	v19.4h, v19.4s
	sqxtn2	v5.8h, v3.4s
	sqxtn2	v18.8h, v7.4s
	uqadd	v3.8h, v0.8h, v0.8h
	uqadd	v0.8h, v4.8h, v0.8h
	sqxtn2	v2.8h, v20.4s
	sqxtn2	v17.8h, v21.4s
	sqxtn2	v19.8h, v22.4s
	uqadd	v4.8h, v5.8h, v18.8h
	uqadd	v1.8h, v1.8h, v3.8h
	add	v0.8h, v0.8h, v0.8h
	add	v0.8h, v0.8h, v0.8h
	uqadd	v3.8h, v17.8h, v17.8h
	uqadd	v2.8h, v2.8h, v19.8h
	uqadd	v4.8h, v4.8h, v17.8h
	uqadd	v0.8h, v1.8h, v0.8h
	uqadd	v1.8h, v2.8h, v3.8h
	add	v2.8h, v4.8h, v4.8h
	add	v2.8h, v2.8h, v2.8h
	uqrshrn	v0.8b, v0.8h, #8
	uqadd	v1.8h, v1.8h, v2.8h
	uqrshrn2	v0.16b, v1.8h, #8
	str	q0, [x1, x0]
	add	x0, x0, #16
	cmp	x0, x13
	b.ls	.L34
.Lfc:
	sub	w13, w2, #8
	cmp	w0, w13
	b.gt	.L188
	ubfiz	x13, x0, #2, #32
	add	x14, x11, x13
	add	x15, x9, x13
	ldp	q0, q1, [x14]
	add	x14, x12, x13
	ldp	q2, q4, [x15]
	add	x15, x10, x13
	add	x13, x8, x13
	ldp	q3, q7, [x14]
	sqxtn	v0.4h, v0.4s
	ldp	q5, q16, [x15]
	sqxtn	v2.4h, v2.4s
	ldp	q6, q17, [x13]
	sqxtn	v3.4h, v3.4s
	sqxtn	v5.4h, v5.4s
	sqxtn	v6.4h, v6.4s
	sqxtn2	v0.8h, v1.4s
	sqxtn2	v2.8h, v4.4s
	sqxtn2	v3.8h, v7.4s
	sqxtn2	v5.8h, v16.4s
	sqxtn2	v6.8h, v17.4s
	uqadd	v0.8h, v0.8h, v2.8h
	uqadd	v2.8h, v5.8h, v5.8h
	uqadd	v1.8h, v3.8h, v6.8h
	uqadd	v0.8h, v0.8h, v5.8h
	uqadd	v1.8h, v1.8h, v2.8h
	shl	v0.8h, v0.8h, #2
	uqadd	v0.8h, v1.8h, v0.8h
	uqrshrn	v0.8b, v0.8h, #8
	str	d0, [x1, w0, uxtw]
	orr	w0, w0, #0x8
.L188:
	sub	w13, w2, #4
	cmp	w0, w13
	b.gt	.L1fc
	mov	w0, w0
	ubfiz	x14, x0, #2, #32
	add	x12, x12, x14
	add	x11, x11, x14
	add	x10, x10, x14
	add	x9, x9, x14
	add	x8, x8, x14
.L1b4:
	ldr	q0, [x11], #16
	ldr	q1, [x10], #16
	ldr	q2, [x12], #16
	add	v0.4s, v1.4s, v0.4s
	ldr	q3, [x9], #16
	ldr	q4, [x8], #16
	add	v1.4s, v1.4s, v1.4s
	add	v0.4s, v0.4s, v3.4s
	add	v2.4s, v2.4s, v4.4s
	shl	v0.4s, v0.4s, #2
	add	v1.4s, v1.4s, v2.4s
	add	v0.4s, v1.4s, v0.4s
	sqxtun	v0.4h, v0.4s
	uqrshrn	v0.8b, v0.8h, #8
	str	s0, [x1, x0]
	add	x0, x0, #4
	cmp	x0, x13
	b.ls	.L1b4
.L1fc:
	ret
	.size	PyrDownVecV_u8, .-PyrDownVecV_u8
