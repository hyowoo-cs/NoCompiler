	.text
	.file	"mulelem.c"
	.globl	mix2
	.p2align	2
	.type	mix2,@function
mix2:
	ldrh	w9, [x3, #2]
	ldrh	w12, [x2, #2]
	ldrh	w8, [x3]
	ldrh	w10, [x1]
	ldrh	w14, [x2, #4]
	mul	w12, w9, w12
	ldrh	w11, [x2]
	ldrh	w13, [x1, #2]
	mul	w10, w8, w10
	mul	w14, w9, w14
	neg	w12, w12
	msub	w10, w9, w11, w10
	ldrh	w15, [x1, #4]
	madd	w12, w8, w13, w12
	ldrh	w11, [x2, #6]
	neg	w13, w14
	ldrh	w14, [x2, #8]
	madd	w13, w8, w15, w13
	ldrh	w15, [x1, #6]
	mul	w11, w9, w11
	strh	w10, [x0]
	ldrh	w10, [x1, #8]
	strh	w12, [x0, #2]
	mul	w12, w9, w14
	neg	w11, w11
	ldrh	w14, [x2, #10]
	madd	w11, w8, w15, w11
	neg	w12, w12
	ldrh	w15, [x2, #12]
	madd	w10, w8, w10, w12
	ldrh	w12, [x2, #14]
	strh	w13, [x0, #4]
	mul	w13, w9, w14
	ldrh	w14, [x1, #10]
	mul	w15, w9, w15
	mul	w9, w9, w12
	ldrh	w12, [x1, #12]
	ldrh	w16, [x1, #14]
	neg	w13, w13
	madd	w13, w8, w14, w13
	neg	w14, w15
	neg	w9, w9
	madd	w12, w8, w12, w14
	madd	w8, w8, w16, w9
	strh	w11, [x0, #6]
	strh	w10, [x0, #8]
	strh	w13, [x0, #10]
	strh	w12, [x0, #12]
	strh	w8, [x0, #14]
	ret
.Lfunc_end0:
	.size	mix2, .Lfunc_end0-mix2

	.globl	mla16
	.p2align	2
	.type	mla16,@function
mla16:
	ldrh	w8, [x2]
	ldrh	w9, [x0]
	ldrh	w10, [x1]
	ldrh	w11, [x0, #2]
	ldrh	w12, [x1, #2]
	ldrh	w13, [x0, #4]
	madd	w9, w8, w10, w9
	ldrh	w14, [x1, #4]
	ldrh	w15, [x0, #6]
	madd	w11, w8, w12, w11
	ldrh	w10, [x1, #6]
	madd	w12, w8, w14, w13
	strh	w9, [x0]
	madd	w8, w8, w10, w15
	strh	w11, [x0, #2]
	strh	w12, [x0, #4]
	strh	w8, [x0, #6]
	ret
.Lfunc_end1:
	.size	mla16, .Lfunc_end1-mla16

	.globl	mla32
	.p2align	2
	.type	mla32,@function
mla32:
	ldp	w9, w10, [x1]
	ldp	w11, w12, [x0]
	ldr	w8, [x2]
	ldp	w13, w14, [x1, #8]
	madd	w9, w8, w9, w11
	ldp	w15, w11, [x0, #8]
	madd	w10, w8, w10, w12
	madd	w12, w8, w13, w15
	madd	w8, w8, w14, w11
	stp	w9, w10, [x0]
	stp	w12, w8, [x0, #8]
	ret
.Lfunc_end2:
	.size	mla32, .Lfunc_end2-mla32

	.globl	wmix
	.p2align	2
	.type	wmix,@function
wmix:
	ldp	w12, w13, [x0]
	ldp	w16, w17, [x0, #8]
	ldrh	w8, [x3]
	ldrh	w11, [x1, #2]
	ldrh	w14, [x1, #4]
	ldrh	w15, [x1, #6]
	ldrh	w10, [x1]
	madd	w11, w8, w11, w13
	ldrh	w9, [x3, #2]
	madd	w14, w8, w14, w16
	ldrh	w18, [x1, #8]
	madd	w15, w8, w15, w17
	ldrh	w3, [x1, #10]
	madd	w10, w8, w10, w12
	ldrh	w13, [x1, #12]
	ldrh	w16, [x1, #14]
	ldp	w17, w1, [x0, #24]
	ldp	w4, w12, [x0, #16]
	madd	w13, w8, w13, w17
	ldrh	w17, [x2, #2]
	madd	w12, w8, w3, w12
	ldrh	w3, [x2]
	madd	w18, w8, w18, w4
	madd	w8, w8, w16, w1
	ldrh	w16, [x2, #4]
	ldrh	w1, [x2, #6]
	msub	w11, w9, w17, w11
	ldrh	w17, [x2, #8]
	msub	w10, w9, w3, w10
	msub	w14, w9, w16, w14
	ldrh	w16, [x2, #10]
	msub	w15, w9, w1, w15
	ldrh	w1, [x2, #14]
	msub	w17, w9, w17, w18
	ldrh	w18, [x2, #12]
	stp	w10, w11, [x0]
	msub	w10, w9, w16, w12
	msub	w8, w9, w1, w8
	msub	w11, w9, w18, w13
	stp	w14, w15, [x0, #8]
	stp	w17, w10, [x0, #16]
	stp	w11, w8, [x0, #24]
	ret
.Lfunc_end3:
	.size	wmix, .Lfunc_end3-wmix

	.globl	swmix16
	.p2align	2
	.type	swmix16,@function
swmix16:
	ldp	w11, w12, [x0]
	ldrsh	w8, [x2]
	ldrsh	w9, [x1]
	ldrsh	w10, [x1, #2]
	ldp	w15, w16, [x0, #8]
	madd	w9, w8, w9, w11
	ldrsh	w13, [x1, #4]
	madd	w10, w8, w10, w12
	ldrsh	w14, [x1, #6]
	ldp	w11, w12, [x0, #16]
	ldrsh	w17, [x1, #8]
	madd	w13, w8, w13, w15
	ldrsh	w18, [x1, #10]
	madd	w14, w8, w14, w16
	ldrsh	w15, [x1, #12]
	stp	w9, w10, [x0]
	ldrsh	w16, [x1, #14]
	madd	w11, w8, w17, w11
	ldp	w17, w1, [x0, #24]
	madd	w9, w8, w18, w12
	stp	w13, w14, [x0, #8]
	madd	w10, w8, w15, w17
	madd	w8, w8, w16, w1
	stp	w11, w9, [x0, #16]
	stp	w10, w8, [x0, #24]
	ret
.Lfunc_end4:
	.size	swmix16, .Lfunc_end4-swmix16

	.globl	swmix
	.p2align	2
	.type	swmix,@function
swmix:
	ldpsw	x9, x8, [x3]
	ldpsw	x10, x11, [x1]
	ldpsw	x12, x13, [x2]
	mul	x10, x8, x10
	mul	x13, x9, x13
	msub	x10, x9, x12, x10
	ldpsw	x14, x12, [x2, #8]
	neg	x13, x13
	madd	x11, x8, x11, x13
	mul	x14, x9, x14
	mul	x9, x9, x12
	ldpsw	x12, x15, [x1, #8]
	neg	x13, x14
	neg	x9, x9
	stp	x10, x11, [x0]
	madd	x12, x8, x12, x13
	madd	x8, x8, x15, x9
	stp	x12, x8, [x0, #16]
	ret
.Lfunc_end5:
	.size	swmix, .Lfunc_end5-swmix

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
