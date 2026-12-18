# unroll_l unrolled twice: correct only because the signature makes n even (an odd n runs the
# counter past zero); the loops align 2:1, the ratio the typed trip counts predict (n / 1 against
# n / 2).
#: fn unroll_r [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ, 2 ∣ n, n < 2^60
#:   out    a0: int
#:   stack  0
	.text
	.globl	unroll_r
	.p2align	2
	.type	unroll_r,@function
unroll_r:
	li	a3, 0
	beqz	a1, .LBB0_2
.LBB0_1:
	#: inv [j] a0: int(ρ + 8n − 8j), a1: int(j), a3: int where 2 ≤ j ≤ n, 2 ∣ j decreases j
	ld	a4, 0(a0)
	ld	a5, 8(a0)
	add	a3, a4, a3
	add	a3, a5, a3
	addi	a1, a1, -2
	addi	a0, a0, 16
	bnez	a1, .LBB0_1
.LBB0_2:
	mv	a0, a3
	ret
.Lfunc_end0:
	.size	unroll_r, .Lfunc_end0-unroll_r
