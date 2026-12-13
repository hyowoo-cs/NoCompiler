# Level-2 out-of-place example (build.sh, check.sh): the candidate for add3 of a64-placed_l.so,
# 12 bytes, placed in unused text or a new segment by `equiv prove --patched`.
	.text
	.globl	add3
	.p2align	2
	.type	add3,@function
add3:
	add	x0, x0, #1
	add	x0, x0, #2
	ret
	.size	add3, .-add3
