	// the switch of a64_switch_l.s without a table: (x + 1) * 10 when x <= 3, else 0
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	mov	w1, w0
	add	x1, x1, #1
	mov	x2, #10
	mul	x1, x1, x2
	cmp	w0, #3
	csel	x0, x1, xzr, ls
	ret
	.size	f, .-f
