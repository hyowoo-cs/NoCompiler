# Typed binary32 dot product: fmadd per element, result stored at ω.
#: fn dotf [ρ, σ, n, ω]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n), x3: int(ω)
#:   borrow ρ ↦ bytes[4n] ro, σ ↦ bytes[4n] ro, ω ↦ bytes[4] rw
#:   where  n ≤ 256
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
    fmadd s0, s1, s2, s0
    subs x2, x2, #1
    b.ne .Lloop
.Lexit:
    str  s0, [x3]
    ret
	.size dotf, .-dotf
