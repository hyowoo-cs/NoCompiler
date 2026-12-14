	.text
	.file	"fp_map3.c"
	.globl	fma3                            // -- Begin function fma3
	.p2align	2
	.type	fma3,@function
fma3:                                   // @fma3
// %bb.0:
	cmp	x4, #1
	b.lt	.LBB0_8
// %bb.1:
	b.ne	.LBB0_3
// %bb.2:
	mov	x8, xzr
	b	.LBB0_6
.LBB0_3:
	and	x8, x4, #0xfffffffffffffffe
	mov	x9, x0
	mov	x10, x3
	mov	x11, x8
	mov	x12, x2
	mov	x13, x1
.LBB0_4:                                // =>This Inner Loop Header: Depth=1
	ldr	q0, [x13], #16
	ldr	q1, [x12], #16
	subs	x11, x11, #2
	fmul	v0.2d, v0.2d, v1.2d
	ldr	q1, [x10], #16
	fadd	v0.2d, v0.2d, v1.2d
	str	q0, [x9], #16
	b.ne	.LBB0_4
// %bb.5:
	cmp	x8, x4
	b.eq	.LBB0_8
.LBB0_6:
	lsl	x12, x8, #3
	sub	x9, x4, x8
	add	x8, x0, x12
	add	x10, x3, x12
	add	x11, x2, x12
	add	x12, x1, x12
.LBB0_7:                                // =>This Inner Loop Header: Depth=1
	ldr	d0, [x12], #8
	ldr	d1, [x11], #8
	subs	x9, x9, #1
	fmul	d0, d0, d1
	ldr	d1, [x10], #8
	fadd	d0, d0, d1
	str	d0, [x8], #8
	b.ne	.LBB0_7
.LBB0_8:
	ret
.Lfunc_end0:
	.size	fma3, .Lfunc_end0-fma3
                                        // -- End function
	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
