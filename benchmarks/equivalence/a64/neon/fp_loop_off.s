	.text
	.file	"fp_loop.c"
	.globl	dotn
	.p2align	2
	.type	dotn,@function
dotn:
	movi	d0, #0000000000000000
	cmp	x3, #1
	b.lt	.LBB0_2
.LBB0_1:
	ldr	d1, [x1], #8
	ldr	d2, [x2], #8
	subs	x3, x3, #1
	fmul	d1, d1, d2
	fadd	d0, d0, d1
	b.ne	.LBB0_1
.LBB0_2:
	str	d0, [x0]
	ret
.Lfunc_end0:
	.size	dotn, .Lfunc_end0-dotn

	.globl	dotnf
	.p2align	2
	.type	dotnf,@function
dotnf:
	movi	d0, #0000000000000000
	cmp	x3, #1
	b.lt	.LBB1_2
.LBB1_1:
	ldr	s1, [x1], #4
	ldr	s2, [x2], #4
	subs	x3, x3, #1
	fmul	s1, s1, s2
	fadd	s0, s0, s1
	b.ne	.LBB1_1
.LBB1_2:
	str	s0, [x0]
	ret
.Lfunc_end1:
	.size	dotnf, .Lfunc_end1-dotnf

	.globl	sumn
	.p2align	2
	.type	sumn,@function
sumn:
	movi	d0, #0000000000000000
	cmp	x2, #1
	b.lt	.LBB2_2
.LBB2_1:
	ldr	d1, [x1], #8
	subs	x2, x2, #1
	fadd	d0, d0, d1
	b.ne	.LBB2_1
.LBB2_2:
	str	d0, [x0]
	ret
.Lfunc_end2:
	.size	sumn, .Lfunc_end2-sumn

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
