# fp_typed_l.s with the trip count a multiple of 4 in the signature (fp_typed_u_r.s: unrolled 4 times).
#: fn dotf [ρ, σ, n, ω]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n), x3: int(ω)
#:   borrow ρ ↦ bytes[4n] ro, σ ↦ bytes[4n] ro, ω ↦ bytes[4] rw
#:   where  n ≤ 256, 4 | n
#:   stack  0
	.text
	.globl dotf
	.p2align 2
	.type dotf,@function
dotf:
    movi d0, #0
    cbz  x2, .Lexit
.Lloop:
    #: inv [k] x0: int(ρ + 4n − 4k), x1: int(σ + 4n − 4k), x2: int(k), x3: int(ω) where 1 ≤ k ≤ n decreases k
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmul s1, s1, s2
    fadd s0, s0, s1
    subs x2, x2, #1
    b.ne .Lloop
.Lexit:
    str  s0, [x3]
    ret
	.size dotf, .-dotf
