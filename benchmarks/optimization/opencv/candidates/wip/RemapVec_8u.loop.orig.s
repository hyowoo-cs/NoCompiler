	mov	x0, xzr
	add	x12, x4, #4
	ldr	q1, [x3], #16
	ldurh	w16, [x12, #-4]
	movi	v20.4s, #64, lsl #8
	add	x0, x0, #4
	uzp2	v2.8h, v1.8h, v0.8h
	uzp1	v3.8h, v1.8h, v0.8h
	add	x16, x11, x16, lsl #5
	cmp	x0, x10
	ext	v1.16b, v2.16b, v2.16b, #8
	ext	v4.16b, v3.16b, v3.16b, #8
	smull	v1.4s, v2.4h, v1.4h
	smlal	v1.4s, v3.4h, v4.4h
	smov	x13, v1.s[0]
	smov	x14, v1.s[1]
	smov	x17, v1.s[3]
	add	x15, x9, x13
	add	x13, x8, x13
	ldp	s3, s2, [x15]
	add	x15, x9, x14
	ldp	s7, s6, [x13]
	add	x13, x8, x14
	ldp	s18, s17, [x13]
	smov	x13, v1.s[2]
	zip1	v2.8b, v3.8b, v2.8b
	ldp	s4, s3, [x15]
	ldurh	w15, [x12, #-2]
	zip1	v6.8b, v7.8b, v6.8b
	ldrh	w14, [x12]
	zip1	v7.8b, v18.8b, v17.8b
	movi	v18.4s, #64, lsl #8
	zip1	v3.8b, v4.8b, v3.8b
	ldp	q19, q4, [x16]
	ushll	v2.8h, v2.8b, #0
	add	x15, x11, x15, lsl #5
	add	x16, x9, x13
	ushll	v6.8h, v6.8b, #0
	add	x14, x11, x14, lsl #5
	add	x13, x8, x13
	ldr	q5, [x15, #16]
	ushll	v7.8h, v7.8b, #0
	uzp1	v16.8h, v2.8h, v4.8h
	ushll	v3.8h, v3.8b, #0
	uzp2	v2.8h, v2.8h, v4.8h
	uzp1	v21.8h, v6.8h, v19.8h
	uzp2	v6.8h, v6.8h, v19.8h
	uzp1	v17.8h, v3.8h, v5.8h
	uzp2	v3.8h, v3.8h, v5.8h
	ext	v4.16b, v16.16b, v16.16b, #8
	ext	v5.16b, v17.16b, v17.16b, #8
	smlal	v18.4s, v16.4h, v4.4h
	ext	v4.16b, v2.16b, v2.16b, #8
	ldr	q16, [x15]
	ldrh	w15, [x12, #2]
	add	x12, x12, #8
	smlal	v20.4s, v17.4h, v5.4h
	uzp1	v5.8h, v7.8h, v16.8h
	ext	v17.16b, v21.16b, v21.16b, #8
	smlal	v18.4s, v2.4h, v4.4h
	ext	v2.16b, v3.16b, v3.16b, #8
	uzp2	v4.8h, v7.8h, v16.8h
	ext	v7.16b, v6.16b, v6.16b, #8
	ext	v16.16b, v5.16b, v5.16b, #8
	smlal	v20.4s, v3.4h, v2.4h
	smlal	v18.4s, v21.4h, v17.4h
	ext	v2.16b, v4.16b, v4.16b, #8
	smlal	v20.4s, v5.4h, v16.4h
	smlal	v18.4s, v6.4h, v7.4h
	smlal	v20.4s, v4.4h, v2.4h
	sqshrn	v2.4h, v18.4s, #15
	sqshrn2	v2.8h, v20.4s, #15
	sqxtun	v2.8b, v2.8h
	str	d2, [x2]
	ldp	s2, s1, [x16]
	add	x16, x9, x17
	ldp	q19, q4, [x14]
	zip1	v1.8b, v2.8b, v1.8b
	ldp	s3, s2, [x16]
	zip1	v2.8b, v3.8b, v2.8b
	ldp	s5, s3, [x13]
	ushll	v1.8h, v1.8b, #0
	add	x13, x11, x15, lsl #5
	add	x15, x8, x17
	ldp	s17, s16, [x15]
	zip1	v3.8b, v5.8b, v3.8b
	ldr	q7, [x13, #16]
	movi	v5.4s, #64, lsl #8
	uzp1	v6.8h, v1.8h, v4.8h
	ushll	v2.8h, v2.8b, #0
	uzp2	v1.8h, v1.8h, v4.8h
	zip1	v16.8b, v17.8b, v16.8b
	uzp1	v18.8h, v2.8h, v7.8h
	ushll	v3.8h, v3.8b, #0
	uzp2	v2.8h, v2.8h, v7.8h
	ext	v4.16b, v6.16b, v6.16b, #8
	ext	v20.16b, v1.16b, v1.16b, #8
	ushll	v7.8h, v16.8b, #0
	ldr	q16, [x13]
	uzp1	v17.8h, v3.8h, v19.8h
	uzp2	v3.8h, v3.8h, v19.8h
	smlal	v5.4s, v6.4h, v4.4h
	movi	v4.4s, #64, lsl #8
	ext	v6.16b, v18.16b, v18.16b, #8
	ext	v19.16b, v17.16b, v17.16b, #8
	smlal	v5.4s, v1.4h, v20.4h
	uzp1	v1.8h, v7.8h, v16.8h
	ext	v20.16b, v2.16b, v2.16b, #8
	smlal	v4.4s, v18.4h, v6.4h
	ext	v6.16b, v3.16b, v3.16b, #8
	smlal	v5.4s, v17.4h, v19.4h
	smlal	v4.4s, v2.4h, v20.4h
	uzp2	v2.8h, v7.8h, v16.8h
	ext	v7.16b, v1.16b, v1.16b, #8
	smlal	v5.4s, v3.4h, v6.4h
	ext	v3.16b, v2.16b, v2.16b, #8
	smlal	v4.4s, v1.4h, v7.4h
	sqshrn	v1.4h, v5.4s, #15
	smlal	v4.4s, v2.4h, v3.4h
	sqshrn2	v1.8h, v4.4s, #15
	sqxtun	v1.8b, v1.8h
	str	d1, [x2, #8]
	add	x2, x2, #16
	b.ls	0x238b30
