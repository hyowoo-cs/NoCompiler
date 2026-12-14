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
	cbz	x0, 1f
	stp	x29, x30, [sp, #-32]!
	str	x19, [sp, #16]
	mov	x29, sp
	mov	x19, x0
	sub	x0, x0, #1
	bl	fs
	add	x0, x0, x19, lsl #1
	ldr	x19, [sp, #16]
	ldp	x29, x30, [sp], #32
1:	ret
	.size	f, .-f
	.globl	fs
	.p2align	2
	.type	fs,%function
fs:
	b	f
	.size	fs, .-fs
