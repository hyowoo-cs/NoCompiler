	// the region of a64_region_l.s, the other order; it goes back to the original's code after the
	// region (orig_0x…: an address of the original, linked where the candidate is placed)
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	add	x0, x0, x2
	add	x0, x0, x1
	b	orig_0x12a0
	.size	f, .-f
