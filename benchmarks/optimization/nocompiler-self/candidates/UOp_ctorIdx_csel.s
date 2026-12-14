	// UOp.ctorIdx (boxed result 2 * min(tag, 10) + 1) without the jump table
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	and	w8, w0, #0xff
	mov	w9, #10
	cmp	w8, #10
	csel	w8, w8, w9, lo
	lsl	w8, w8, #1
	orr	w0, w8, #1
	ret
	.size	f, .-f
