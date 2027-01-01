	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.text
	.globl	exp_on_interval_between_negative_one_quarter_and_0_excl
	.p2align	2
	.type	exp_on_interval_between_negative_one_quarter_and_0_excl,@function
exp_on_interval_between_negative_one_quarter_and_0_excl:
	# expq_ai.s with 1 in place of 2 in the nudge before the last srai of x^4,
	# so x^4/4 rounds down where it should round up.
	# For a = -536870705 it returns 1672462580, not 1672462581.
	lui	a1, 65536
	lui	a2, 262144
	addw	a1, a0, a1
	lui	a4, 174763
	mul	a3, a1, a1
	addiw	a4, a4, -1365
	add	a3, a3, a2
	srai	a3, a3, 31
	mul	a5, a3, a1
	mul	a6, a3, a3
	add	a5, a5, a2
	add	a6, a6, a2
	srai	a5, a5, 31
	srai	a6, a6, 31
	addi	a6, a6, 1
	srai	a6, a6, 2
	addw	a5, a5, a6
	mul	a5, a5, a4
	lui	a4, 462683
	add	a5, a5, a2
	addiw	a4, a4, -1900
	srai	a5, a5, 31
	addw	a5, a5, a3
	srai	a6, a5, 63
	addi	a5, a5, 1
	add	a5, a5, a6
	srai	a5, a5, 1
	addw	a5, a5, a1
	mul	a5, a5, a4
	add	a5, a5, a2
	srai	a5, a5, 31
	addw	a0, a5, a4
	ret
.Lfunc_end0:
	.size	exp_on_interval_between_negative_one_quarter_and_0_excl, .Lfunc_end0-exp_on_interval_between_negative_one_quarter_and_0_excl
