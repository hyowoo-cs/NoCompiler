// OcTreeNode::getMaxChildLogOdds() const — candidate. x0 = this; layout {children @0, float value @8}.
// The FP operations are the compiler's and in the same order (fmaxnm(v0, -FLT_MAX) for child 0, then
// fcmp v_i, max; fcsel gt for children 1..7): that chain is serial and fixed. What changes is the integer
// side: the 8 child pointers come from 4 ldp issued at once instead of 8 ldr interleaved with the chain.
    .text
    .globl getMaxChildLogOdds
    .p2align 2
    .type getMaxChildLogOdds,%function
getMaxChildLogOdds:
    ldr x8, [x0]
    mov w1, #-8388609
    fmov s1, w1
    cbz x8, .Lnone
    ldp x9, x10, [x8]
    ldp x11, x12, [x8, #16]
    ldp x13, x14, [x8, #32]
    ldp x15, x16, [x8, #48]
    fmov s0, s1
    cbz x9, .Lc1
    ldr s0, [x9, #8]
    fmaxnm s0, s0, s1
.Lc1:
    cbz x10, .Lc2
    ldr s2, [x10, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc2:
    cbz x11, .Lc3
    ldr s2, [x11, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc3:
    cbz x12, .Lc4
    ldr s2, [x12, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc4:
    cbz x13, .Lc5
    ldr s2, [x13, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc5:
    cbz x14, .Lc6
    ldr s2, [x14, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc6:
    cbz x15, .Lc7
    ldr s2, [x15, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc7:
    cbz x16, .Lc8
    ldr s2, [x16, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lc8:
    ret
.Lnone:
    fmov s0, s1
    ret
    .size getMaxChildLogOdds, .-getMaxChildLogOdds
