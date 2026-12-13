	// RWOp.ctorIdx___boxed (boxed tag in, boxed result 2 * min(tag, 15) + 1 out) without the jump table
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	ubfx	w8, w0, #1, #8
	mov	w9, #15
	cmp	w8, #15
	csel	w8, w8, w9, lo
	lsl	w8, w8, #1
	orr	w0, w8, #1
	ret
	.size	f, .-f
