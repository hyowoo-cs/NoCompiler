	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.file	"expq.c"
	.text
	.globl	exp_on_interval_between_negative_one_quarter_and_0_excl # -- Begin function exp_on_interval_between_negative_one_quarter_and_0_excl
	.p2align	2
	.type	exp_on_interval_between_negative_one_quarter_and_0_excl,@function
exp_on_interval_between_negative_one_quarter_and_0_excl: # @exp_on_interval_between_negative_one_quarter_and_0_excl
# %bb.0:
	lui	a2, 65536
	lui	a1, 262144
	addw	a0, a0, a2
	lui	a5, 524288
	addiw	a4, a5, -1
	bne	a0, a5, .LBB0_2
# %bb.1:
	mv	a3, a4
	sext.w	a7, a4
	lui	a2, 786432
	mul	a6, a7, a0
	addi	a2, a2, 1
	lui	t0, 262144
	bltz	a6, .LBB0_3
	j	.LBB0_4
.LBB0_2:
	mul	a2, a0, a0
	add	a2, a2, a1
	srli	a3, a2, 31
	sext.w	a7, a3
	lui	a2, 786432
	mul	a6, a7, a0
	addi	a2, a2, 1
	lui	t0, 262144
	bgez	a6, .LBB0_4
.LBB0_3:
	mv	t0, a2
.LBB0_4:
	add	a6, t0, a6
	srai	t0, a6, 63
	srli	t0, t0, 33
	add	a6, a6, t0
	srli	a6, a6, 31
	beq	a7, a5, .LBB0_6
# %bb.5:
	mul	a4, a7, a7
	add	a4, a4, a1
	srli	a4, a4, 31
.LBB0_6:
	andi	a5, a4, 3
	srli	a7, a4, 31
	sraiw	a4, a4, 2
	addi	a7, a7, 1
	sltu	a5, a7, a5
	lui	a7, 174763
	addi	a7, a7, -1365
	add	a4, a4, a5
	addw	a6, a4, a6
	mul	a4, a6, a7
	lui	a5, 262144
	bgez	a6, .LBB0_8
# %bb.7:
	mv	a5, a2
.LBB0_8:
	add	a4, a5, a4
	srai	a5, a4, 63
	srli	a5, a5, 33
	add	a4, a4, a5
	srli	a4, a4, 31
	add	a3, a3, a4
	andi	a4, a3, 1
	srliw	a5, a3, 31
	sltu	a4, a5, a4
	lui	a5, 462683
	sraiw	a3, a3, 1
	add	a0, a3, a0
	addw	a4, a0, a4
	addi	a0, a5, -1900
	mul	a3, a4, a0
	bgez	a4, .LBB0_10
# %bb.9:
	mv	a1, a2
.LBB0_10:
	add	a1, a1, a3
	srai	a2, a1, 63
	srli	a2, a2, 33
	add	a1, a1, a2
	srli	a1, a1, 31
	addw	a0, a1, a0
	ret
.Lfunc_end0:
	.size	exp_on_interval_between_negative_one_quarter_and_0_excl, .Lfunc_end0-exp_on_interval_between_negative_one_quarter_and_0_excl
                                        # -- End function
	.ident	"Ubuntu clang version 21.1.8 (6ubuntu1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
