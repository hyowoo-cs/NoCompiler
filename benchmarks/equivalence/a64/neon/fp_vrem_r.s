# fp_vmap32_l.s:adds as clang -O2 vectorizes it (uint32_t count): a .2s loop over n & ~1 elements
# (the count computed in 33 bits), a scalar remainder loop entered after it or, for n = 1 or
# output arrays overlapping the inputs (x2 - x0 < 16), from the start for all n elements.
# addrembad: the remainder subtracts.
	.text
	.globl	addrem
	.p2align	2
	.type	addrem,@function
addrem:
	cbz	w3, .LA9
	subs	w8, w3, #1
	b.eq	.LA7
	sub	x9, x2, x0
	cmp	x9, #16
	b.lo	.LA7
	sub	x9, x2, x1
	cmp	x9, #16
	b.lo	.LA7
	add	x11, x8, #1
	and	x12, x11, #0x1fffffffe
	lsl	x10, x12, #2
	sub	w3, w3, w12
	add	x8, x0, x10
	add	x9, x2, x10
	add	x10, x1, x10
	mov	x13, x12
.LA5:
	ldr	d0, [x0], #8
	ldr	d1, [x1], #8
	subs	x13, x13, #2
	fadd	v0.2s, v0.2s, v1.2s
	str	d0, [x2], #8
	b.ne	.LA5
	cmp	x11, x12
	b.ne	.LA8
	b	.LA9
.LA7:
	mov	x8, x0
	mov	x9, x2
	mov	x10, x1
.LA8:
	ldr	s0, [x8], #4
	ldr	s1, [x10], #4
	subs	w3, w3, #1
	fadd	s0, s0, s1
	str	s0, [x9], #4
	b.ne	.LA8
.LA9:
	ret
	.globl	addrembad
	.p2align	2
	.type	addrembad,@function
addrembad:
	cbz	w3, .LB9
	subs	w8, w3, #1
	b.eq	.LB7
	sub	x9, x2, x0
	cmp	x9, #16
	b.lo	.LB7
	sub	x9, x2, x1
	cmp	x9, #16
	b.lo	.LB7
	add	x11, x8, #1
	and	x12, x11, #0x1fffffffe
	lsl	x10, x12, #2
	sub	w3, w3, w12
	add	x8, x0, x10
	add	x9, x2, x10
	add	x10, x1, x10
	mov	x13, x12
.LB5:
	ldr	d0, [x0], #8
	ldr	d1, [x1], #8
	subs	x13, x13, #2
	fadd	v0.2s, v0.2s, v1.2s
	str	d0, [x2], #8
	b.ne	.LB5
	cmp	x11, x12
	b.ne	.LB8
	b	.LB9
.LB7:
	mov	x8, x0
	mov	x9, x2
	mov	x10, x1
.LB8:
	ldr	s0, [x8], #4
	ldr	s1, [x10], #4
	subs	w3, w3, #1
	fsub	s0, s0, s1
	str	s0, [x9], #4
	b.ne	.LB8
.LB9:
	ret
