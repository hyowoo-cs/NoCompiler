	.text
	.file	"fp_vloop.c"
	.globl	dotv
	.p2align	2
	.type	dotv,@function
dotv:
	movi	v0.2d, #0000000000000000
	cmp	x3, #1
	b.lt	.LBB0_3
	mov	x8, xzr
.LBB0_2:
	ldr	q1, [x1], #16
	ldr	q2, [x2], #16
	add	x8, x8, #2
	cmp	x8, x3
	fmul	v1.2d, v1.2d, v2.2d
	fadd	v0.2d, v0.2d, v1.2d
	b.lt	.LBB0_2
.LBB0_3:
	faddp	d0, v0.2d
	str	d0, [x0]
	ret
.Lfunc_end0:
	.size	dotv, .Lfunc_end0-dotv

	.globl	sumv
	.p2align	2
	.type	sumv,@function
sumv:
	movi	v0.2d, #0000000000000000
	cmp	x2, #1
	b.lt	.LBB1_3
	mov	x8, xzr
.LBB1_2:
	ldr	q1, [x1], #16
	add	x8, x8, #2
	cmp	x8, x2
	fadd	v0.2d, v0.2d, v1.2d
	b.lt	.LBB1_2
.LBB1_3:
	faddp	d0, v0.2d
	str	d0, [x0]
	ret
.Lfunc_end1:
	.size	sumv, .Lfunc_end1-sumv

	.globl	dotvf
	.p2align	2
	.type	dotvf,@function
dotvf:
	movi	v0.2d, #0000000000000000
	cmp	x3, #1
	b.lt	.LBB2_3
	mov	x8, xzr
.LBB2_2:
	ldr	q1, [x1], #16
	ldr	q2, [x2], #16
	add	x8, x8, #4
	cmp	x8, x3
	fmul	v1.4s, v1.4s, v2.4s
	fadd	v0.4s, v0.4s, v1.4s
	b.lt	.LBB2_2
.LBB2_3:
	faddp	v0.4s, v0.4s, v0.4s
	faddp	s0, v0.2s
	str	s0, [x0]
	ret
.Lfunc_end2:
	.size	dotvf, .Lfunc_end2-dotvf

	.globl	dotv2f
	.p2align	2
	.type	dotv2f,@function
dotv2f:
	movi	d0, #0000000000000000
	cmp	x3, #1
	b.lt	.LBB3_3
	mov	x8, xzr
.LBB3_2:
	ldr	d1, [x1], #8
	ldr	d2, [x2], #8
	add	x8, x8, #2
	cmp	x8, x3
	fmul	v1.2s, v1.2s, v2.2s
	fadd	v0.2s, v0.2s, v1.2s
	b.lt	.LBB3_2
.LBB3_3:
	faddp	s0, v0.2s
	str	s0, [x0]
	ret
.Lfunc_end3:
	.size	dotv2f, .Lfunc_end3-dotv2f

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
