	.text
	.file	"fp_simd.c"
	.globl	dot4
	.p2align	2
	.type	dot4,@function
dot4:
	ldp	d0, d1, [x1]
	ldp	d2, d3, [x2]
	fmul	d0, d0, d2
	fmul	d1, d1, d3
	ldp	d3, d4, [x1, #16]
	fadd	d0, d0, d1
	ldp	d2, d1, [x2, #16]
	fmul	d2, d3, d2
	fmul	d1, d4, d1
	fadd	d0, d0, d2
	fadd	d0, d0, d1
	str	d0, [x0]
	ret
.Lfunc_end0:
	.size	dot4, .Lfunc_end0-dot4

	.globl	dot4v
	.p2align	2
	.type	dot4v,@function
dot4v:
	ldp	q0, q3, [x2]
	ldp	q1, q2, [x1]
	fmul	v0.2d, v1.2d, v0.2d
	fmla	v0.2d, v3.2d, v2.2d
	faddp	v0.2d, v0.2d, v0.2d
	str	d0, [x0]
	ret
.Lfunc_end1:
	.size	dot4v, .Lfunc_end1-dot4v

	.globl	sum8
	.p2align	2
	.type	sum8,@function
sum8:
	ldp	d0, d1, [x1]
	fadd	d0, d0, d1
	ldp	d1, d2, [x1, #16]
	fadd	d0, d0, d1
	fadd	d0, d0, d2
	ldp	d1, d2, [x1, #32]
	fadd	d0, d0, d1
	fadd	d0, d0, d2
	ldp	d1, d2, [x1, #48]
	fadd	d0, d0, d1
	fadd	d0, d0, d2
	str	d0, [x0]
	ret
.Lfunc_end2:
	.size	sum8, .Lfunc_end2-sum8

	.globl	sum8v
	.p2align	2
	.type	sum8v,@function
sum8v:
	ldp	q0, q1, [x1]
	ldp	q2, q3, [x1, #32]
	fadd	v0.2d, v0.2d, v1.2d
	fadd	v1.2d, v2.2d, v3.2d
	fadd	v0.2d, v0.2d, v1.2d
	faddp	v0.2d, v0.2d, v0.2d
	str	d0, [x0]
	ret
.Lfunc_end3:
	.size	sum8v, .Lfunc_end3-sum8v

	.globl	sum8f
	.p2align	2
	.type	sum8f,@function
sum8f:
	ldp	s0, s1, [x1]
	fadd	s0, s0, s1
	ldp	s1, s2, [x1, #8]
	fadd	s0, s0, s1
	fadd	s0, s0, s2
	ldp	s1, s2, [x1, #16]
	fadd	s0, s0, s1
	fadd	s0, s0, s2
	ldp	s1, s2, [x1, #24]
	fadd	s0, s0, s1
	fadd	s0, s0, s2
	str	s0, [x0]
	ret
.Lfunc_end4:
	.size	sum8f, .Lfunc_end4-sum8f

	.globl	sum8fv
	.p2align	2
	.type	sum8fv,@function
sum8fv:
	ldp	q0, q1, [x1]
	fadd	v0.4s, v0.4s, v1.4s
	faddp	v0.4s, v0.4s, v0.4s
	faddp	v0.4s, v0.4s, v0.4s
	str	s0, [x0]
	ret
.Lfunc_end5:
	.size	sum8fv, .Lfunc_end5-sum8fv

	.globl	sub2
	.p2align	2
	.type	sub2,@function
sub2:
	ldp	d0, d1, [x1]
	ldp	d2, d3, [x2]
	fsub	d0, d0, d2
	fsub	d1, d1, d3
	str	d0, [x0]
	str	d1, [x0, #8]
	ret
.Lfunc_end6:
	.size	sub2, .Lfunc_end6-sub2

	.globl	sub2v
	.p2align	2
	.type	sub2v,@function
sub2v:
	ldr	q0, [x1]
	ldr	q1, [x2]
	fsub	v0.2d, v0.2d, v1.2d
	str	q0, [x0]
	ret
.Lfunc_end7:
	.size	sub2v, .Lfunc_end7-sub2v

	.globl	sum2
	.p2align	2
	.type	sum2,@function
sum2:
	ldp	d0, d1, [x1]
	fadd	d0, d0, d1
	str	d0, [x0]
	ret
.Lfunc_end8:
	.size	sum2, .Lfunc_end8-sum2

	.globl	sum2v
	.p2align	2
	.type	sum2v,@function
sum2v:
	ldr	q0, [x1]
	faddp	d0, v0.2d
	str	d0, [x0]
	ret
.Lfunc_end9:
	.size	sum2v, .Lfunc_end9-sum2v

	.globl	sum2f
	.p2align	2
	.type	sum2f,@function
sum2f:
	ldp	s0, s1, [x1]
	fadd	s0, s0, s1
	str	s0, [x0]
	ret
.Lfunc_end10:
	.size	sum2f, .Lfunc_end10-sum2f

	.globl	sum2fv
	.p2align	2
	.type	sum2fv,@function
sum2fv:
	ldr	d0, [x1]
	faddp	s0, v0.2s
	str	s0, [x0]
	ret
.Lfunc_end11:
	.size	sum2fv, .Lfunc_end11-sum2fv

	.globl	sum4
	.p2align	2
	.type	sum4,@function
sum4:
	ldp	d0, d1, [x1]
	fadd	d0, d0, d1
	ldp	d1, d2, [x1, #16]
	fadd	d0, d0, d1
	fadd	d0, d0, d2
	str	d0, [x0]
	ret
.Lfunc_end12:
	.size	sum4, .Lfunc_end12-sum4

	.globl	sum4v
	.p2align	2
	.type	sum4v,@function
sum4v:
	ldp	q0, q1, [x1]
	fadd	v0.2d, v0.2d, v1.2d
	faddp	d0, v0.2d
	str	d0, [x0]
	ret
.Lfunc_end13:
	.size	sum4v, .Lfunc_end13-sum4v

	.globl	axpye
	.p2align	2
	.type	axpye,@function
axpye:
	ldp	d1, d2, [x1]
	ldr	d0, [x3, #8]
	fmul	d1, d0, d1
	fmul	d0, d0, d2
	ldp	d2, d3, [x2]
	fadd	d1, d1, d2
	fadd	d0, d0, d3
	stp	d1, d0, [x0]
	ret
.Lfunc_end14:
	.size	axpye, .Lfunc_end14-axpye

	.globl	axpyev
	.p2align	2
	.type	axpyev,@function
axpyev:
	ldr	q0, [x2]
	ldr	q1, [x1]
	ldr	q2, [x3]
	fmla	v0.2d, v1.2d, v2.d[1]
	str	q0, [x0]
	ret
.Lfunc_end15:
	.size	axpyev, .Lfunc_end15-axpyev

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
