	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.file	"srdhm.c"
	.text
	.globl	SaturatingRoundingDoublingHighMul # -- Begin function SaturatingRoundingDoublingHighMul
	.p2align	2
	.type	SaturatingRoundingDoublingHighMul,@function
SaturatingRoundingDoublingHighMul:      # @SaturatingRoundingDoublingHighMul
# %bb.0:
	lui	a2, 524288
	mul	a3, a1, a0
	xor	a0, a0, a2
	xor	a1, a1, a2
	or	a0, a0, a1
	lui	a1, 262144
	bgez	a3, .LBB0_2
# %bb.1:
	lui	a1, 786432
	addi	a1, a1, 1
.LBB0_2:
	bnez	a0, .LBB0_4
# %bb.3:
	addi	a0, a2, -1
	sext.w	a0, a0
	ret
.LBB0_4:
	add	a1, a1, a3
	srai	a0, a1, 63
	srli	a0, a0, 33
	add	a0, a1, a0
	srli	a0, a0, 31
	sext.w	a0, a0
	ret
.Lfunc_end0:
	.size	SaturatingRoundingDoublingHighMul, .Lfunc_end0-SaturatingRoundingDoublingHighMul
                                        # -- End function
	.ident	"Ubuntu clang version 21.1.8 (6ubuntu1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
