	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.text
	.globl	SaturatingRoundingDoublingHighMul
	.p2align	2
	.type	SaturatingRoundingDoublingHighMul,@function
SaturatingRoundingDoublingHighMul:
	# round(a * b / 2^31) with the TFLite tie rule, saturating the one
	# overflow INT32_MIN * INT32_MIN. Adding 2^30 and arithmetic-shifting
	# by 31 matches the signed nudge plus toward-zero divide on both signs.
	# The only result above INT32_MAX is 2^31, which min clamps.
	mul	a0, a0, a1
	lui	a2, 262144
	lui	a3, 524288
	add	a0, a0, a2
	addiw	a3, a3, -1
	srai	a0, a0, 31
	min	a0, a0, a3
	ret
.Lfunc_end0:
	.size	SaturatingRoundingDoublingHighMul, .Lfunc_end0-SaturatingRoundingDoublingHighMul
