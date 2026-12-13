	.text
	.globl	corner16_c
	.p2align	2
	.type	corner16_c,@function
corner16_c:
	sub	sp, sp, #64
	ldp	w10, w11, [x1, #4]
	ldrb	w8, [x0]
	ldr	w14, [x1, #20]
	mov	w9, #1000
	ldp	w12, w13, [x1, #12]
	ldrb	w10, [x0, w10, sxtw]
	ldrb	w11, [x0, w11, sxtw]
	dup	v17.8h, w9
	ldrb	w14, [x0, w14, sxtw]
	sub	w10, w8, w10
	sub	w11, w8, w11
	ldrb	w12, [x0, w12, sxtw]
	ldrb	w13, [x0, w13, sxtw]
	strh	w10, [sp, #2]
	sub	w14, w8, w14
	strh	w11, [sp, #4]
	sub	w12, w8, w12
	ldp	w10, w11, [x1, #24]
	sub	w13, w8, w13
	strh	w12, [sp, #6]
	strh	w13, [sp, #8]
	ldrb	w10, [x0, w10, sxtw]
	ldrb	w11, [x0, w11, sxtw]
	strh	w14, [sp, #10]
	ldp	w12, w13, [x1, #32]
	sub	w10, w8, w10
	sub	w11, w8, w11
	strh	w10, [sp, #12]
	ldrb	w12, [x0, w12, sxtw]
	ldrb	w10, [x0, w13, sxtw]
	strh	w11, [sp, #14]
	ldp	w11, w13, [x1, #40]
	sub	w12, w8, w12
	sub	w14, w8, w10
	ldr	w10, [x1]
	strh	w12, [sp, #16]
	ldrb	w11, [x0, w11, sxtw]
	ldrb	w12, [x0, w13, sxtw]
	strh	w14, [sp, #18]
	ldp	w13, w14, [x1, #48]
	sub	w11, w8, w11
	sub	w12, w8, w12
	ldur	q0, [sp, #2]
	strh	w11, [sp, #20]
	ldur	q1, [sp, #4]
	ldrb	w10, [x0, w10, sxtw]
	ldrb	w11, [x0, w14, sxtw]
	strh	w12, [sp, #22]
	ldrb	w13, [x0, w13, sxtw]
	ldp	w14, w12, [x1, #56]
	sub	w11, w8, w11
	sub	w13, w8, w13
	smax	v2.8h, v0.8h, v1.8h
	strh	w11, [sp, #26]
	ldur	q3, [sp, #6]
	smin	v0.8h, v0.8h, v1.8h
	ldrb	w12, [x0, w12, sxtw]
	strh	w13, [sp, #24]
	ldrb	w13, [x0, w14, sxtw]
	smax	v1.8h, v2.8h, v3.8h
	ldur	q2, [sp, #8]
	ldur	q6, [sp, #10]
	sub	w12, w8, w12
	sub	w13, w8, w13
	smin	v3.8h, v0.8h, v3.8h
	strh	w12, [sp, #30]
	sub	w10, w8, w10
	ldp	w11, w12, [x1, #64]
	strh	w13, [sp, #28]
	smax	v1.8h, v1.8h, v2.8h
	smin	v2.8h, v3.8h, v2.8h
	ldp	w13, w14, [x1, #72]
	ldrb	w11, [x0, w11, sxtw]
	ldrb	w12, [x0, w12, sxtw]
	strh	w10, [sp]
	smax	v1.8h, v1.8h, v6.8h
	smin	v2.8h, v2.8h, v6.8h
	ldur	q6, [sp, #14]
	sub	w11, w8, w11
	ldrb	w13, [x0, w13, sxtw]
	ldrb	w14, [x0, w14, sxtw]
	strh	w11, [sp, #32]
	sub	w11, w8, w12
	strh	w11, [sp, #34]
	ldur	q0, [sp, #18]
	sub	w11, w8, w13
	ldur	q4, [sp, #20]
	sub	w12, w8, w14
	strh	w11, [sp, #36]
	strh	w12, [sp, #38]
	ldur	q7, [sp, #22]
	ldp	w11, w12, [x1, #80]
	smax	v5.8h, v0.8h, v4.8h
	smin	v4.8h, v0.8h, v4.8h
	ldur	q16, [sp, #24]
	ldrb	w11, [x0, w11, sxtw]
	ldrb	w12, [x0, w12, sxtw]
	smax	v3.8h, v5.8h, v7.8h
	ldur	q5, [sp, #12]
	smin	v4.8h, v4.8h, v7.8h
	sub	w11, w8, w11
	sub	w12, w8, w12
	smax	v1.8h, v1.8h, v5.8h
	strh	w11, [sp, #40]
	smin	v2.8h, v2.8h, v5.8h
	smax	v3.8h, v3.8h, v16.8h
	ldur	q7, [sp, #26]
	strh	w12, [sp, #42]
	ldp	w10, w11, [x1, #88]
	smax	v1.8h, v1.8h, v6.8h
	ldr	q5, [sp, #16]
	smin	v4.8h, v4.8h, v16.8h
	smax	v3.8h, v3.8h, v7.8h
	ldur	q16, [sp, #28]
	smin	v2.8h, v2.8h, v6.8h
	ldrb	w10, [x0, w10, sxtw]
	ldr	q6, [sp]
	smax	v1.8h, v1.8h, v5.8h
	smin	v4.8h, v4.8h, v7.8h
	sub	w10, w8, w10
	smax	v3.8h, v3.8h, v16.8h
	smin	v2.8h, v2.8h, v5.8h
	strh	w10, [sp, #44]
	ldrb	w10, [x0, w11, sxtw]
	ldur	q7, [sp, #30]
	smax	v18.8h, v1.8h, v6.8h
	smin	v4.8h, v4.8h, v16.8h
	sub	w9, w8, w10
	mov	w10, #64536
	smax	v1.8h, v1.8h, v0.8h
	strh	w9, [sp, #46]
	smax	v3.8h, v3.8h, v7.8h
	ldr	w9, [x1, #96]
	ldr	q16, [sp, #32]
	smin	v17.8h, v18.8h, v17.8h
	smin	v6.8h, v2.8h, v6.8h
	ldrb	w9, [x0, w9, sxtw]
	dup	v18.8h, w10
	smin	v4.8h, v4.8h, v7.8h
	smax	v3.8h, v3.8h, v16.8h
	smin	v0.8h, v2.8h, v0.8h
	sub	w8, w8, w9
	smin	v1.8h, v17.8h, v1.8h
	strh	w8, [sp, #48]
	smax	v6.8h, v6.8h, v18.8h
	smin	v2.8h, v4.8h, v16.8h
	smax	v7.8h, v3.8h, v5.8h
	ldur	q4, [sp, #34]
	smax	v3.8h, v3.8h, v4.8h
	smax	v0.8h, v6.8h, v0.8h
	smin	v5.8h, v2.8h, v5.8h
	smin	v1.8h, v1.8h, v7.8h
	movi	v6.2d, #0000000000000000
	smin	v2.8h, v2.8h, v4.8h
	smax	v0.8h, v0.8h, v5.8h
	smin	v1.8h, v1.8h, v3.8h
	smax	v0.8h, v0.8h, v2.8h
	sqsub	v1.8h, v6.8h, v1.8h
	smax	v0.8h, v0.8h, v1.8h
	smaxv	h0, v0.8h
	smov	w8, v0.h[0]
	sub	w0, w8, #1
	add	sp, sp, #64
	ret
	.size	corner16_c, .-corner16_c
