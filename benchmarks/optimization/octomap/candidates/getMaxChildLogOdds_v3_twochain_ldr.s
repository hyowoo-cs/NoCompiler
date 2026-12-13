// OcTreeNode::getMaxChildLogOdds() const — candidate v3 (v2 with ldr instead of ldp: the N2-based a78ae model issues ldp x as two L01 ops and loses throughput; NOT provable by NoCompiler today; see README).
// The compiler's loop is one serial chain max = (v_i > max) ? v_i : max over 8 children. v2 runs two
// independent chains, A over children 0..3 (A0 = fmaxnm(v0, -FLT_MAX), as the compiler) and B over children
// 4..7 (B0 = -FLT_MAX), then max = (B > A) ? B : A. Equal bit for bit to the original under IEEE ordering:
// both accumulators are never NaN, so every compare has a non-NaN right operand; a strict > keeps the
// earliest of equal values (+0/-0 included) in both versions. The merge compare is an FP operation the
// original does not perform, so the relational checker (FP as uninterpreted functions) rejects it.
    .text
    .globl getMaxChildLogOdds
    .p2align 2
    .type getMaxChildLogOdds,%function
getMaxChildLogOdds:
    ldr x8, [x0]
    mov w1, #-8388609
    fmov s1, w1
    cbz x8, .Lnone
    ldr x9, [x8, #0]
    ldr x10, [x8, #8]
    ldr x11, [x8, #16]
    ldr x12, [x8, #24]
    ldr x13, [x8, #32]
    ldr x14, [x8, #40]
    ldr x15, [x8, #48]
    ldr x16, [x8, #56]
    fmov s0, s1
    fmov s3, s1
    cbz x9, .La1
    ldr s0, [x9, #8]
    fmaxnm s0, s0, s1
.La1:
    cbz x10, .Lb0
    ldr s2, [x10, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lb0:
    cbz x13, .Lb1
    ldr s4, [x13, #8]
    fcmp s4, s3
    fcsel s3, s4, s3, gt
.Lb1:
    cbz x11, .Lb2
    ldr s2, [x11, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lb2:
    cbz x14, .Lb3
    ldr s4, [x14, #8]
    fcmp s4, s3
    fcsel s3, s4, s3, gt
.Lb3:
    cbz x12, .Lb4
    ldr s2, [x12, #8]
    fcmp s2, s0
    fcsel s0, s2, s0, gt
.Lb4:
    cbz x15, .Lb5
    ldr s4, [x15, #8]
    fcmp s4, s3
    fcsel s3, s4, s3, gt
.Lb5:
    cbz x16, .Lb6
    ldr s4, [x16, #8]
    fcmp s4, s3
    fcsel s3, s4, s3, gt
.Lb6:
    fcmp s3, s0
    fcsel s0, s3, s0, gt
    ret
.Lnone:
    fmov s0, s1
    ret
    .size getMaxChildLogOdds, .-getMaxChildLogOdds
