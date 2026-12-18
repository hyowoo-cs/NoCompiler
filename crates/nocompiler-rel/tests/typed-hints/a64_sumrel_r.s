// a64_sumrel_l ending at ρ + m: correct only because the signature relates the arguments
// (m = 8n); entry states drawn without it disagree on nearly every sample. (The count in x1
// only names the iteration for the typed checker.)
	.text
	.globl	sumrel
	.p2align	2
#: fn sumrel [ρ, n, m]
#:   in     x0: int(ρ), x1: int(n), x2: int(m)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ, 0 ≤ n < 2^60, m = 8n
#:   out    x0: int
#:   stack  0
sumrel:
	mov	x9, #0
	cbz	x1, .Lz
	add	x2, x2, x0
.Lloop:
	#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x2: int(ρ + 8n), x9: int where 1 ≤ k ≤ n decreases k
	ldr	x10, [x0], #8
	add	x9, x9, x10
	sub	x1, x1, #1
	cmp	x0, x2
	b.ne	.Lloop
.Lz:
	mov	x0, x9
	ret
