	.text
	.file	"alias.c"
	.globl	inc                             // -- Begin function inc
	.p2align	2
	.type	inc,@function
inc:                                    // @inc
	.cfi_startproc
// %bb.0:
	ldr	w8, [x0]
	cmp	w8, #1
	b.lt	.LBB0_3
// %bb.1:
	mov	x8, xzr
.LBB0_2:                                // =>This Inner Loop Header: Depth=1
	ldp	x9, x10, [x0, #8]
	ldrb	w9, [x9, x8]
	add	w9, w9, #1
	strb	w9, [x10, x8]
	add	x8, x8, #1
	ldrsw	x9, [x0]
	cmp	x8, x9
	b.lt	.LBB0_2
.LBB0_3:
	ret
.Lfunc_end0:
	.size	inc, .Lfunc_end0-inc
	.cfi_endproc
                                        // -- End function
	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
