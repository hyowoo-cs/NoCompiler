	.text
	.globl	_start
	.p2align	2
_start:
	bl	f
	b	.
	.globl	f
	.p2align	2
	.type	f,%function
f:
	stp	x29, x30, [sp, #-16]!
	mov	x29, sp
	add	x0, x0, #1
	mov	x9, #6
	bl	g
	add	x0, x0, #1
	add	x0, x0, #1
	ldp	x29, x30, [sp], #16
	ret
	.size	f, .-f
	.globl	g
	.p2align	4
	.type	g,%function
g:
	mul	x0, x0, x0
	ret
	.size	g, .-g
