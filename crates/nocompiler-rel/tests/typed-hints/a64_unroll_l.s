// The sum of n words, one per iteration (n even).
	.text
	.globl	unroll
	.p2align	2
#: fn unroll [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ, 2 ∣ n, 0 ≤ n < 2^60
#:   out    x0: int
#:   stack  0
unroll:
	mov	x9, #0
	cbz	x1, .Ldone
.Lloop:
	#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x9: int where 1 ≤ k ≤ n decreases k
	ldr	x10, [x0], #8
	add	x9, x9, x10
	sub	x1, x1, #1
	cbnz	x1, .Lloop
.Ldone:
	mov	x0, x9
	ret
