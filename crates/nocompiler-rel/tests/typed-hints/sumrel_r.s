# sumrel_l ending at ρ + m: correct only because the signature relates the arguments (m = 8n);
# entry states drawn without it disagree on nearly every sample.
#: fn sumrel_r [ρ, n, m]
#:   in     a0: int(ρ), a1: int(n), a2: int(m)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ, n < 2^60, m = 8n
#:   out    a0: int
#:   stack  0
	.text
	.globl	sumrel_r
	.p2align	2
	.type	sumrel_r,@function
sumrel_r:
	li	a3, 0
	beqz	a2, .LBB0_2
	add	a2, a2, a0
.LBB0_1:
	#: inv [k] a0: int(ρ + 8n − 8k), a2: int(ρ + 8n), a3: int where 1 ≤ k ≤ n decreases k
	ld	a4, 0(a0)
	add	a3, a4, a3
	addi	a0, a0, 8
	bne	a0, a2, .LBB0_1
.LBB0_2:
	mv	a0, a3
	ret
.Lfunc_end0:
	.size	sumrel_r, .Lfunc_end0-sumrel_r
