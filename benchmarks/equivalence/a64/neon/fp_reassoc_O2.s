	.text
	.file	"fp_reassoc.c"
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
.Lfunc_end1:
	.size	sum4, .Lfunc_end1-sum4

	.globl	horner
	.p2align	2
	.type	horner,@function
horner:
	ldp	d2, d1, [x1, #16]
	fmul	d1, d1, d0
	fadd	d1, d1, d2
	ldp	d3, d2, [x1]
	fmul	d1, d1, d0
	fadd	d1, d2, d1
	fmul	d0, d1, d0
	fadd	d0, d3, d0
	str	d0, [x0]
	ret
.Lfunc_end2:
	.size	horner, .Lfunc_end2-horner

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
