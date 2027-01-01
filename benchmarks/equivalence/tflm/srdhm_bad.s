	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.text
	.globl	SaturatingRoundingDoublingHighMul
	.p2align	2
	.type	SaturatingRoundingDoublingHighMul,@function
SaturatingRoundingDoublingHighMul:
	# srdhm_ai.s with srli in place of srai: a negative rounded product turns
	# into a large positive value, so min clamps it to INT32_MAX
	# (a = 65536, b = -65536 gives 2147483647, not -2).
	mul	a0, a0, a1
	lui	a2, 262144
	lui	a3, 524288
	add	a0, a0, a2
	addiw	a3, a3, -1
	srli	a0, a0, 31
	min	a0, a0, a3
	ret
.Lfunc_end0:
	.size	SaturatingRoundingDoublingHighMul, .Lfunc_end0-SaturatingRoundingDoublingHighMul
