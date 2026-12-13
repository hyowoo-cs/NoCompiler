# Level-2 out-of-place example, AArch64 ET_DYN (build.sh): add3 in an 8-byte slot (the candidate
# a64_placed_cand.s needs 12), unchanged code (twice) and data (k) after it, 64 zero bytes of
# unused text, and a build-id note (a PT_NOTE program header); the original.
	.text
	.globl	add3
	.p2align	2
	.type	add3,@function
add3:
	add	x0, x0, #3
	ret
	.size	add3, .-add3
	.globl	twice
	.type	twice,@function
twice:
	lsl	x0, x0, #1
	ret
	.size	twice, .-twice
	.zero	64
	.section	.rodata
	.globl	k
k:
	.word	42
