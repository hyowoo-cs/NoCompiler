	.text
	.globl	PyrDownVecV_u8_orig
	.p2align	2
	.type	PyrDownVecV_u8_orig,@function
PyrDownVecV_u8_orig:
	ldp	x12, x11, [x0]	// 0
	subs	w13, w2, #16	// 4
	ldp	x10, x9, [x0, #16]	// 8
	ldr	x8, [x0, #32]	// c
	b.ge	.L1c	// 10
	mov	w0, wzr	// 14
	b	.Lfc	// 18
.L1c:
	mov	x0, xzr	// 1c
	add	x14, x12, #32	// 20
	add	x15, x8, #32	// 24
	add	x16, x11, #32	// 28
	add	x17, x10, #32	// 2c
	add	x18, x9, #32	// 30
.L34:
	ldp	q0, q2, [x14, #-32]	// 34
	ldp	q3, q7, [x17, #-32]	// 38
	ldp	q4, q5, [x16, #-32]	// 3c
	sqxtn	v1.4h, v0.4s	// 40
	ldp	q16, q17, [x15, #-32]	// 44
	sqxtn	v0.4h, v3.4s	// 48
	ldp	q6, q3, [x18, #-32]	// 4c
	sqxtn	v4.4h, v4.4s	// 50
	sqxtn	v16.4h, v16.4s	// 54
	sqxtn	v6.4h, v6.4s	// 58
	sqxtn2	v1.8h, v2.4s	// 5c
	sqxtn2	v0.8h, v7.4s	// 60
	ldp	q19, q7, [x18], #64	// 64
	sqxtn2	v4.8h, v5.4s	// 68
	sqxtn2	v16.8h, v17.4s	// 6c
	sqxtn2	v6.8h, v3.4s	// 70
	ldp	q18, q3, [x16], #64	// 74
	ldp	q2, q20, [x14], #64	// 78
	ldp	q17, q21, [x17], #64	// 7c
	sqxtn	v5.4h, v18.4s	// 80
	sqxtn	v18.4h, v19.4s	// 84
	uqadd	v4.8h, v4.8h, v6.8h	// 88
	ldp	q19, q22, [x15], #64	// 8c
	sqxtn	v2.4h, v2.4s	// 90
	sqxtn	v17.4h, v17.4s	// 94
	uqadd	v1.8h, v1.8h, v16.8h	// 98
	sqxtn	v19.4h, v19.4s	// 9c
	sqxtn2	v5.8h, v3.4s	// a0
	sqxtn2	v18.8h, v7.4s	// a4
	uqadd	v3.8h, v0.8h, v0.8h	// a8
	uqadd	v0.8h, v4.8h, v0.8h	// ac
	sqxtn2	v2.8h, v20.4s	// b0
	sqxtn2	v17.8h, v21.4s	// b4
	sqxtn2	v19.8h, v22.4s	// b8
	uqadd	v4.8h, v5.8h, v18.8h	// bc
	uqadd	v1.8h, v1.8h, v3.8h	// c0
	shl	v0.8h, v0.8h, #2	// c4
	uqadd	v3.8h, v17.8h, v17.8h	// c8
	uqadd	v2.8h, v2.8h, v19.8h	// cc
	uqadd	v4.8h, v4.8h, v17.8h	// d0
	uqadd	v0.8h, v1.8h, v0.8h	// d4
	uqadd	v1.8h, v2.8h, v3.8h	// d8
	shl	v2.8h, v4.8h, #2	// dc
	uqrshrn	v0.8b, v0.8h, #8	// e0
	uqadd	v1.8h, v1.8h, v2.8h	// e4
	uqrshrn2	v0.16b, v1.8h, #8	// e8
	str	q0, [x1, x0]	// ec
	add	x0, x0, #16	// f0
	cmp	x0, x13	// f4
	b.ls	.L34	// f8
.Lfc:
	sub	w13, w2, #8	// fc
	cmp	w0, w13	// 100
	b.gt	.L188	// 104
	mov	w13, w0	// 108
	ubfiz	x13, x13, #2, #32	// 10c
	add	x14, x11, x13	// 110
	add	x15, x9, x13	// 114
	ldp	q0, q1, [x14]	// 118
	add	x14, x12, x13	// 11c
	ldp	q2, q4, [x15]	// 120
	add	x15, x10, x13	// 124
	add	x13, x8, x13	// 128
	ldp	q3, q7, [x14]	// 12c
	sqxtn	v0.4h, v0.4s	// 130
	ldp	q5, q16, [x15]	// 134
	sqxtn	v2.4h, v2.4s	// 138
	ldp	q6, q17, [x13]	// 13c
	sqxtn	v3.4h, v3.4s	// 140
	sqxtn	v5.4h, v5.4s	// 144
	sqxtn	v6.4h, v6.4s	// 148
	sqxtn2	v0.8h, v1.4s	// 14c
	sqxtn2	v2.8h, v4.4s	// 150
	sqxtn2	v3.8h, v7.4s	// 154
	sqxtn2	v5.8h, v16.4s	// 158
	sqxtn2	v6.8h, v17.4s	// 15c
	uqadd	v0.8h, v0.8h, v2.8h	// 160
	uqadd	v2.8h, v5.8h, v5.8h	// 164
	uqadd	v1.8h, v3.8h, v6.8h	// 168
	uqadd	v0.8h, v0.8h, v5.8h	// 16c
	uqadd	v1.8h, v1.8h, v2.8h	// 170
	shl	v0.8h, v0.8h, #2	// 174
	uqadd	v0.8h, v1.8h, v0.8h	// 178
	uqrshrn	v0.8b, v0.8h, #8	// 17c
	str	d0, [x1, w0, uxtw]	// 180
	orr	w0, w0, #0x8	// 184
.L188:
	sub	w13, w2, #4	// 188
	cmp	w0, w13	// 18c
	b.gt	.L1fc	// 190
	mov	w14, w0	// 194
	mov	w0, w0	// 198
	ubfiz	x14, x14, #2, #32	// 19c
	add	x12, x12, x14	// 1a0
	add	x11, x11, x14	// 1a4
	add	x10, x10, x14	// 1a8
	add	x9, x9, x14	// 1ac
	add	x8, x8, x14	// 1b0
.L1b4:
	ldr	q0, [x11], #16	// 1b4
	ldr	q1, [x10], #16	// 1b8
	ldr	q2, [x12], #16	// 1bc
	add	v0.4s, v1.4s, v0.4s	// 1c0
	ldr	q3, [x9], #16	// 1c4
	ldr	q4, [x8], #16	// 1c8
	add	v1.4s, v1.4s, v1.4s	// 1cc
	add	v0.4s, v0.4s, v3.4s	// 1d0
	add	v2.4s, v2.4s, v4.4s	// 1d4
	shl	v0.4s, v0.4s, #2	// 1d8
	add	v1.4s, v1.4s, v2.4s	// 1dc
	add	v0.4s, v1.4s, v0.4s	// 1e0
	sqxtun	v0.4h, v0.4s	// 1e4
	uqrshrn	v0.8b, v0.8h, #8	// 1e8
	str	s0, [x1, x0]	// 1ec
	add	x0, x0, #4	// 1f0
	cmp	x0, x13	// 1f4
	b.ls	.L1b4	// 1f8
.L1fc:
	ret	// 1fc
	.size	PyrDownVecV_u8_orig, .-PyrDownVecV_u8_orig
