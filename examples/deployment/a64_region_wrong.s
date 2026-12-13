	// a64_region_cand.s with a wrong exit: past the original's lsl (rejected)
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	add	x0, x0, x2
	add	x0, x0, x1
	b	orig_0x12a4
	.size	f, .-f
