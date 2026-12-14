@ Level-2 in-place example, Thumb-2 (ARMv7E-M) ET_EXEC (build.sh): add3 in a 16-byte slot, unchanged code (twice) and data (k) after it; the original.
	.syntax	unified
	.thumb
	.text
	.globl	add3
	.p2align	4
	.type	add3,%function
	.thumb_func
add3:
	adds	r0, r0, #3
	bx	lr
	.p2align	4	@ the slot: the symbol covers 16 bytes in every version
	.size	add3, .-add3
	.globl	twice
	.type	twice,%function
	.thumb_func
twice:
	lsls	r0, r0, #1
	bx	lr
	.size	twice, .-twice
	.section	.rodata
	.globl	k
k:
	.word	42
