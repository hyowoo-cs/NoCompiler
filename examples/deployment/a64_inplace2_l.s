# Several functions in place, AArch64 (build.sh): add3 and dbl in 16-byte slots, mid between them
# unchanged in every version, data (k) after them; the original.
	.text
	.globl	add3
	.p2align	4
	.type	add3,@function
add3:
	add	x0, x0, #3
	ret
	.p2align	4	// the slot: the symbol covers 16 bytes in every version
	.size	add3, .-add3
	.globl	mid
	.type	mid,@function
mid:
	eor	x0, x0, #1
	ret
	.p2align	4
	.size	mid, .-mid
	.globl	dbl
	.type	dbl,@function
dbl:
	lsl	x0, x0, #1
	ret
	.p2align	4
	.size	dbl, .-dbl
	.section	.rodata
	.globl	k
k:
	.word	42
