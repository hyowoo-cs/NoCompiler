# fp_typed_u_l.s unrolled 4 times (as CMSIS-DSP's ARM_MATH_LOOPUNROLL): the counter n >> 2,
# no remainder loop (the signature's 4 | n), the same additions in the same order.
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
    lsr  x9, x2, #2
.Lloop:
    #: inv [k] x0: int(ρ + 4n − 16k), x1: int(σ + 4n − 16k), x2: int(n), x3: int(ω), x9: int(k) where 1 ≤ k, 4k ≤ n decreases k
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmul s1, s1, s2
    fadd s0, s0, s1
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmul s1, s1, s2
    fadd s0, s0, s1
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmul s1, s1, s2
    fadd s0, s0, s1
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmul s1, s1, s2
    fadd s0, s0, s1
    subs x9, x9, #1
    b.ne .Lloop
.Lexit:
    str  s0, [x3]
    ret
	.size dotf, .-dotf
