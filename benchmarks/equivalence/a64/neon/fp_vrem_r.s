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
# addrem4: the same with a .4s loop over n & ~3 elements (clang -O2 -ffast-math, vector width 4;
# its fadd swaps the operands, so not bit-exact against adds):
# the scalar remainder entered also for n < 8 or overlapping arrays (x2 - x0 < 32)
	.globl	addrem4
	.p2align	2
	.type	addrem4,@function
addrem4:
	cbz	w3, .LC9
	sub	w8, w3, #1
	cmp	w8, #7
	b.lo	.LC7
	sub	x9, x2, x0
	cmp	x9, #32
	b.lo	.LC7
	sub	x9, x2, x1
	cmp	x9, #32
	b.lo	.LC7
	add	x11, x8, #1
	and	x12, x11, #0x1fffffffc
	lsl	x10, x12, #2
	sub	w3, w3, w12
	add	x8, x0, x10
	add	x9, x2, x10
	add	x10, x1, x10
	mov	x13, x12
.LC5:
	ldr	q0, [x0], #16
	ldr	q1, [x1], #16
	subs	x13, x13, #4
	fadd	v0.4s, v1.4s, v0.4s
	str	q0, [x2], #16
	b.ne	.LC5
	cmp	x11, x12
	b.ne	.LC8
	b	.LC9
.LC7:
	mov	x8, x0
	mov	x9, x2
	mov	x10, x1
.LC8:
	ldr	s0, [x8], #4
	ldr	s1, [x10], #4
	subs	w3, w3, #1
	fadd	s0, s1, s0
	str	s0, [x9], #4
	b.ne	.LC8
.LC9:
	ret
	.size	addrem4, .-addrem4

# addrem8: as clang -O3 vectorizes it: eight elements per iteration in two .4s registers
# (ldp/stp q), the pointers kept 16 bytes ahead of the elements (ldp q0, q1, [x15, #-16])
	.globl	addrem8
	.p2align	2
	.type	addrem8,@function
addrem8:
	cbz	w3, .LD9
	sub	w8, w3, #1
	cmp	w8, #7
	b.lo	.LD7
	sub	x9, x2, x0
	cmp	x9, #32
	b.lo	.LD7
	sub	x9, x2, x1
	cmp	x9, #32
	b.lo	.LD7
	add	x11, x8, #1
	add	x13, x1, #16
	and	x12, x11, #0x1fffffff8
	add	x14, x2, #16
	lsl	x10, x12, #2
	sub	w3, w3, w12
	add	x8, x0, x10
	add	x9, x2, x10
	add	x10, x1, x10
	add	x15, x0, #16
	mov	x16, x12
.LD5:
	ldp	q0, q1, [x15, #-16]
	add	x15, x15, #32
	subs	x16, x16, #8
	ldp	q2, q3, [x13, #-16]
	add	x13, x13, #32
	fadd	v0.4s, v0.4s, v2.4s
	fadd	v1.4s, v1.4s, v3.4s
	stp	q0, q1, [x14, #-16]
	add	x14, x14, #32
	b.ne	.LD5
	cmp	x11, x12
	b.ne	.LD8
	b	.LD9
.LD7:
	mov	x8, x0
	mov	x9, x2
	mov	x10, x1
.LD8:
	ldr	s0, [x8], #4
	ldr	s1, [x10], #4
	subs	w3, w3, #1
	fadd	s0, s0, s1
	str	s0, [x9], #4
	b.ne	.LD8
.LD9:
	ret
	.size	addrem8, .-addrem8
