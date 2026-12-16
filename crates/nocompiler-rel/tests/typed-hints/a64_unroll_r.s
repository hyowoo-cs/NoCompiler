// a64_unroll_l unrolled twice: correct only because the signature makes n even.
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
	#: inv [j] x0: int(ρ + 8n − 8j), x1: int(j), x9: int where 2 ≤ j ≤ n, 2 ∣ j decreases j
	ldr	x10, [x0], #8
	ldr	x11, [x0], #8
	add	x9, x9, x10
	add	x9, x9, x11
	sub	x1, x1, #2
	cbnz	x1, .Lloop
.Ldone:
	mov	x0, x9
	ret
