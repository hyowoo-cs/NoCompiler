	// a64_switch_r.s, wrong in case 2 (31)
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	mov	w1, w0
	add	x1, x1, #1
	mov	x2, #10
	mul	x1, x1, x2
	cmp	w0, #2
	cinc	x1, x1, eq
	cmp	w0, #3
	csel	x0, x1, xzr, ls
	ret
	.size	f, .-f
