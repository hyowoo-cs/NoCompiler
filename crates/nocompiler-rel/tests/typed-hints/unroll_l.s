# The sum of n words, one per iteration.
#: fn unroll_l [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ, 2 ∣ n, n < 2^60
#:   out    a0: int
#:   stack  0
	.text
	.globl	unroll_l
	.p2align	2
	.type	unroll_l,@function
unroll_l:
	li	a3, 0
	beqz	a1, .LBB0_2
.LBB0_1:
	#: inv [k] a0: int(ρ + 8n − 8k), a1: int(k), a3: int where 1 ≤ k ≤ n decreases k
	ld	a4, 0(a0)
	add	a3, a4, a3
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, .LBB0_1
.LBB0_2:
	mv	a0, a3
	ret
.Lfunc_end0:
	.size	unroll_l, .Lfunc_end0-unroll_l
