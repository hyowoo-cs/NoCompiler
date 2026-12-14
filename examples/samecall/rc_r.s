	.text
	.globl	_start
	.p2align	2
_start:
	bl	f
	b	.
	.globl	f
	.p2align	2
	.type	f,%function
// f(p, n): n times, decrement the 32-bit count at p (a reference count through an object pointer)
// inside a 32-byte frame that saves x19; the loop head 0x10018 is a cut whose slots must read back
// after the store through x0
f:
	stp	x29, x30, [sp, #-32]!
	str	x19, [sp, #16]
	mov	x29, sp
	mov	x19, x1
1:	ldr	w8, [x0]
	add	w8, w8, #-1
	str	w8, [x0]
	subs	x19, x19, #1
	b.ne	1b
	ldr	x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	ret
	.size	f, .-f
