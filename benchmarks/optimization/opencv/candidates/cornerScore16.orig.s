	.text
	.globl	corner16
	.p2align	2
	.type	corner16,@function
corner16:
	sub	sp, sp, #64	// 0
	ldpsw	x10, x11, [x1, #4]	// 4
	ldrb	w8, [x0]	// 8
	ldrsw	x14, [x1, #20]	// c
	mov	w9, #1000	// 10
	ldpsw	x12, x13, [x1, #12]	// 14
	ldrb	w10, [x0, x10]	// 18
	ldrb	w11, [x0, x11]	// 1c
	dup	v17.8h, w9	// 20
	ldrb	w14, [x0, x14]	// 24
	sub	w10, w8, w10	// 28
	sub	w11, w8, w11	// 2c
	ldrb	w12, [x0, x12]	// 30
	ldrb	w13, [x0, x13]	// 34
	strh	w10, [sp, #2]	// 38
	sub	w14, w8, w14	// 3c
	strh	w11, [sp, #4]	// 40
	sub	w12, w8, w12	// 44
	ldpsw	x10, x11, [x1, #24]	// 48
	sub	w13, w8, w13	// 4c
	strh	w12, [sp, #6]	// 50
	strh	w13, [sp, #8]	// 54
	ldrb	w10, [x0, x10]	// 58
	ldrb	w11, [x0, x11]	// 5c
	strh	w14, [sp, #10]	// 60
	ldpsw	x12, x13, [x1, #32]	// 64
	sub	w10, w8, w10	// 68
	sub	w11, w8, w11	// 6c
	strh	w10, [sp, #12]	// 70
	ldrb	w12, [x0, x12]	// 74
	ldrb	w10, [x0, x13]	// 78
	strh	w11, [sp, #14]	// 7c
	ldpsw	x11, x13, [x1, #40]	// 80
	sub	w12, w8, w12	// 84
	sub	w14, w8, w10	// 88
	ldrsw	x10, [x1]	// 8c
	strh	w12, [sp, #16]	// 90
	ldrb	w11, [x0, x11]	// 94
	ldrb	w12, [x0, x13]	// 98
	strh	w14, [sp, #18]	// 9c
	ldpsw	x13, x14, [x1, #48]	// a0
	sub	w11, w8, w11	// a4
	sub	w12, w8, w12	// a8
	ldur	q0, [sp, #2]	// ac
	strh	w11, [sp, #20]	// b0
	ldur	q1, [sp, #4]	// b4
	ldrb	w10, [x0, x10]	// b8
	ldrb	w11, [x0, x14]	// bc
	strh	w12, [sp, #22]	// c0
	ldrb	w13, [x0, x13]	// c4
	ldpsw	x14, x12, [x1, #56]	// c8
	sub	w11, w8, w11	// cc
	sub	w13, w8, w13	// d0
	smax	v2.8h, v0.8h, v1.8h	// d4
	strh	w11, [sp, #26]	// d8
	ldur	q3, [sp, #6]	// dc
	smin	v0.8h, v0.8h, v1.8h	// e0
	ldrb	w12, [x0, x12]	// e4
	strh	w13, [sp, #24]	// e8
	ldrb	w13, [x0, x14]	// ec
	smax	v1.8h, v2.8h, v3.8h	// f0
	ldur	q2, [sp, #8]	// f4
	ldur	q6, [sp, #10]	// f8
	sub	w12, w8, w12	// fc
	sub	w13, w8, w13	// 100
	smin	v3.8h, v0.8h, v3.8h	// 104
	strh	w12, [sp, #30]	// 108
	sub	w10, w8, w10	// 10c
	ldpsw	x11, x12, [x1, #64]	// 110
	strh	w13, [sp, #28]	// 114
	smax	v1.8h, v1.8h, v2.8h	// 118
	smin	v2.8h, v3.8h, v2.8h	// 11c
	ldpsw	x13, x14, [x1, #72]	// 120
	ldrb	w11, [x0, x11]	// 124
	ldrb	w12, [x0, x12]	// 128
	strh	w10, [sp]	// 12c
	smax	v1.8h, v1.8h, v6.8h	// 130
	smin	v2.8h, v2.8h, v6.8h	// 134
	ldur	q6, [sp, #14]	// 138
	sub	w11, w8, w11	// 13c
	ldrb	w13, [x0, x13]	// 140
	ldrb	w14, [x0, x14]	// 144
	strh	w11, [sp, #32]	// 148
	sub	w11, w8, w12	// 14c
	strh	w11, [sp, #34]	// 150
	ldur	q0, [sp, #18]	// 154
	sub	w11, w8, w13	// 158
	ldur	q4, [sp, #20]	// 15c
	sub	w12, w8, w14	// 160
	strh	w11, [sp, #36]	// 164
	strh	w12, [sp, #38]	// 168
	ldur	q7, [sp, #22]	// 16c
	ldpsw	x11, x12, [x1, #80]	// 170
	smax	v5.8h, v0.8h, v4.8h	// 174
	smin	v4.8h, v0.8h, v4.8h	// 178
	ldur	q16, [sp, #24]	// 17c
	ldrb	w11, [x0, x11]	// 180
	ldrb	w12, [x0, x12]	// 184
	smax	v3.8h, v5.8h, v7.8h	// 188
	ldur	q5, [sp, #12]	// 18c
	smin	v4.8h, v4.8h, v7.8h	// 190
	sub	w11, w8, w11	// 194
	sub	w12, w8, w12	// 198
	smax	v1.8h, v1.8h, v5.8h	// 19c
	strh	w11, [sp, #40]	// 1a0
	smin	v2.8h, v2.8h, v5.8h	// 1a4
	smax	v3.8h, v3.8h, v16.8h	// 1a8
	ldur	q7, [sp, #26]	// 1ac
	strh	w12, [sp, #42]	// 1b0
	ldpsw	x10, x11, [x1, #88]	// 1b4
	smax	v1.8h, v1.8h, v6.8h	// 1b8
	ldr	q5, [sp, #16]	// 1bc
	smin	v4.8h, v4.8h, v16.8h	// 1c0
	smax	v3.8h, v3.8h, v7.8h	// 1c4
	ldur	q16, [sp, #28]	// 1c8
	smin	v2.8h, v2.8h, v6.8h	// 1cc
	ldrb	w10, [x0, x10]	// 1d0
	ldr	q6, [sp]	// 1d4
	smax	v1.8h, v1.8h, v5.8h	// 1d8
	smin	v4.8h, v4.8h, v7.8h	// 1dc
	sub	w10, w8, w10	// 1e0
	smax	v3.8h, v3.8h, v16.8h	// 1e4
	smin	v2.8h, v2.8h, v5.8h	// 1e8
	strh	w10, [sp, #44]	// 1ec
	ldrb	w10, [x0, x11]	// 1f0
	ldur	q7, [sp, #30]	// 1f4
	smax	v18.8h, v1.8h, v6.8h	// 1f8
	smin	v4.8h, v4.8h, v16.8h	// 1fc
	sub	w9, w8, w10	// 200
	mov	w10, #64536	// 204
	smax	v1.8h, v1.8h, v0.8h	// 208
	strh	w9, [sp, #46]	// 20c
	smax	v3.8h, v3.8h, v7.8h	// 210
	ldrsw	x9, [x1, #96]	// 214
	ldr	q16, [sp, #32]	// 218
	smin	v17.8h, v18.8h, v17.8h	// 21c
	smin	v6.8h, v2.8h, v6.8h	// 220
	ldrb	w9, [x0, x9]	// 224
	dup	v18.8h, w10	// 228
	smin	v4.8h, v4.8h, v7.8h	// 22c
	smax	v3.8h, v3.8h, v16.8h	// 230
	smin	v0.8h, v2.8h, v0.8h	// 234
	sub	w8, w8, w9	// 238
	smin	v1.8h, v17.8h, v1.8h	// 23c
	strh	w8, [sp, #48]	// 240
	smax	v6.8h, v6.8h, v18.8h	// 244
	smin	v2.8h, v4.8h, v16.8h	// 248
	smax	v7.8h, v3.8h, v5.8h	// 24c
	ldur	q4, [sp, #34]	// 250
	smax	v3.8h, v3.8h, v4.8h	// 254
	smax	v0.8h, v6.8h, v0.8h	// 258
	smin	v5.8h, v2.8h, v5.8h	// 25c
	smin	v1.8h, v1.8h, v7.8h	// 260
	movi	v6.2d, #0000000000000000	// 264
	smin	v2.8h, v2.8h, v4.8h	// 268
	smax	v0.8h, v0.8h, v5.8h	// 26c
	smin	v1.8h, v1.8h, v3.8h	// 270
	smax	v0.8h, v0.8h, v2.8h	// 274
	sqsub	v1.8h, v6.8h, v1.8h	// 278
	smax	v0.8h, v0.8h, v1.8h	// 27c
	smaxv	h0, v0.8h	// 280
	smov	w8, v0.h[0]	// 284
	sub	w0, w8, #1	// 288
	add	sp, sp, #64	// 28c
	ret	// 290
	.size	corner16, .-corner16
