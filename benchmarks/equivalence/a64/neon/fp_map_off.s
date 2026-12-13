	.text
	.file	"fp_map.c"
	.globl	fma3
	.p2align	2
	.type	fma3,@function
fma3:
	cmp	x4, #1
	b.lt	.LBB0_2
.LBB0_1:
	ldr	d0, [x1], #8
	ldr	d1, [x2], #8
	subs	x4, x4, #1
	fmul	d0, d0, d1
	ldr	d1, [x3], #8
	fadd	d0, d0, d1
	str	d0, [x0], #8
	b.ne	.LBB0_1
.LBB0_2:
	ret
.Lfunc_end0:
	.size	fma3, .Lfunc_end0-fma3

	.globl	sqadd
	.p2align	2
	.type	sqadd,@function
sqadd:
	cmp	x2, #1
	b.lt	.LBB1_2
.LBB1_1:
	ldr	d0, [x1], #8
	ldr	d1, [x0]
	subs	x2, x2, #1
	fmul	d0, d0, d0
	fadd	d0, d0, d1
	str	d0, [x0], #8
	b.ne	.LBB1_1
.LBB1_2:
	ret
.Lfunc_end1:
	.size	sqadd, .Lfunc_end1-sqadd

	.globl	fma3f
	.p2align	2
	.type	fma3f,@function
fma3f:
	cmp	x4, #1
	b.lt	.LBB2_2
.LBB2_1:
	ldr	s0, [x1], #4
	ldr	s1, [x2], #4
	subs	x4, x4, #1
	fmul	s0, s0, s1
	ldr	s1, [x3], #4
	fadd	s0, s0, s1
	str	s0, [x0], #4
	b.ne	.LBB2_1
.LBB2_2:
	ret
.Lfunc_end2:
	.size	fma3f, .Lfunc_end2-fma3f

	.globl	axpy
	.p2align	2
	.type	axpy,@function
axpy:
	cmp	x2, #1
	b.lt	.LBB3_2
.LBB3_1:
	ldr	d1, [x1], #8
	ldr	d2, [x0]
	subs	x2, x2, #1
	fmul	d1, d1, d0
	fadd	d1, d1, d2
	str	d1, [x0], #8
	b.ne	.LBB3_1
.LBB3_2:
	ret
.Lfunc_end3:
	.size	axpy, .Lfunc_end3-axpy

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
