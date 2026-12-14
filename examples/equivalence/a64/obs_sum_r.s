// a wrong sum (subtracts) of n 64-bit words at x0
	.text
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	mov	x2, #0
	cbz	x1, .Lexit
.Lloop:
	ldr	x3, [x0], #8
	sub	x2, x2, x3
	subs	x1, x1, #1
	b.ne	.Lloop
.Lexit:
	mov	x0, x2
	ret
	.size	sum, .-sum
