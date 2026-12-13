	// instDecidableEqROp: min(a, 29) == min(b, 29) on the tags, without the jump tables
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	and	w8, w0, #0xff
	and	w9, w1, #0xff
	mov	w10, #29
	cmp	w8, #29
	csel	w8, w8, w10, lo
	cmp	w9, #29
	csel	w9, w9, w10, lo
	cmp	w8, w9
	cset	w0, eq
	ret
	.size	f, .-f
