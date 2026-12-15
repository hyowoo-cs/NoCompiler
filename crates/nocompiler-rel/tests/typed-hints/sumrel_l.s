# The sum of n words; m (the byte length) is an argument the left side ignores.
#: fn sumrel_l [ρ, n, m]
#:   in     a0: int(ρ), a1: int(n), a2: int(m)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ, n < 2^60, m = 8n
#:   out    a0: int
#:   stack  0
	.text
	.globl	sumrel_l
	.p2align	2
	.type	sumrel_l,@function
sumrel_l:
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
	.size	sumrel_l, .Lfunc_end0-sumrel_l
