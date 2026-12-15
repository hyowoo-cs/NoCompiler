# fp_recip_l.s as a reciprocal multiply: 1 / d once, then x · (1 / d).
#: fn recip [ω]
#:   in     x0: int(ω)
#:   borrow ω ↦ bytes[4] rw
#:   stack  0
	.text
	.globl recip
	.p2align 2
	.type recip,@function
recip:
    fmov s2, #1.0
    fdiv s2, s2, s1
    fmul s0, s0, s2
    ret
	.size recip, .-recip
