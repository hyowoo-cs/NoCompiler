# Typed binary32 map loop: out[i] = fma(x[i], x[i], x[i]) (fp_typed_map_l.s contracted).
#: fn mapf [ρ, σ, n]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n)
#:   borrow ρ ↦ bytes[4n] rw, σ ↦ bytes[4n] ro
#:   where  n ≤ 256
#:   stack  0
	.text
	.globl mapf
	.p2align 2
	.type mapf,@function
mapf:
    cbz  x2, .Lexit
.Lloop:
    #: inv [k] x0: int(ρ + 4n − 4k), x1: int(σ + 4n − 4k), x2: int(k) where 1 ≤ k ≤ n decreases k
    ldr  s0, [x1], #4
    fmadd s1, s0, s0, s0
    str  s1, [x0], #4
    subs x2, x2, #1
    b.ne .Lloop
.Lexit:
    ret
	.size mapf, .-mapf
