	.text
	.file	"fp_ret.c"
	.globl	axpyr
	.p2align	2
	.type	axpyr,@function
axpyr:
	fmul	d0, d0, d1
	fadd	d0, d0, d2
	ret
.Lfunc_end0:
	.size	axpyr, .Lfunc_end0-axpyr

	.globl	axpyrf
	.p2align	2
	.type	axpyrf,@function
axpyrf:
	fmul	s0, s0, s1
	fadd	s0, s0, s2
	ret
.Lfunc_end1:
	.size	axpyrf, .Lfunc_end1-axpyrf

	.globl	dotr
	.p2align	2
	.type	dotr,@function
dotr:
	movi	d0, #0000000000000000
	cmp	x2, #1
	b.lt	.LBB2_2
.LBB2_1:
	ldr	d1, [x0], #8
	ldr	d2, [x1], #8
	subs	x2, x2, #1
	fmul	d1, d1, d2
	fadd	d0, d0, d1
	b.ne	.LBB2_1
.LBB2_2:
	ret
.Lfunc_end2:
	.size	dotr, .Lfunc_end2-dotr

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
