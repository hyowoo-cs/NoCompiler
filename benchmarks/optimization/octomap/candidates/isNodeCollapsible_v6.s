// OcTreeBaseImpl<OcTreeNode,AbstractOccupancyOcTree>::isNodeCollapsible(const OcTreeNode*) const — candidate v6.
// x1 = node; node layout {OcTreeNode** children; float value}. Returns w0 = collapsible.
// v1 with the first child's value reloaded in each iteration, as the compiler does (a value held in a
// SIMD register across the loop cannot be stated in a cut certificate). The same loop over children 1..7;
// nodeHasChildren(c) = c->children && OR of its 8 pointers, read with 4 ldp + 7 orr and one branch instead of
// 8 dependent load/branch pairs. The value is compared (same fcmp s0, s1) before the grandchild scan: every
// failing check returns 0 and nothing is written, so the order of checks is free.
    .text
    .globl isNodeCollapsible
    .p2align 2
    .type isNodeCollapsible,%function
isNodeCollapsible:
    ldr x8, [x1]
    cbz x8, .Lfalse
    ldr x9, [x8]
    cbz x9, .Lfalse
    ldr x10, [x9]
    cbz x10, .Linit
    ldp x11, x12, [x10]
    ldp x13, x14, [x10, #16]
    ldp x15, x16, [x10, #32]
    ldp x17, x2, [x10, #48]
    orr x11, x11, x12
    orr x13, x13, x14
    orr x15, x15, x16
    orr x17, x17, x2
    orr x11, x11, x13
    orr x15, x15, x17
    orr x11, x11, x15
    cbnz x11, .Lfalse
.Linit:
    mov x10, #8
.Lloop:
    ldr x11, [x8, x10]
    cbz x11, .Lfalse
    ldr s0, [x9, #8]
    ldr s1, [x11, #8]
    ldr x12, [x11]
    fcmp s0, s1
    b.ne .Lfalse
    cbz x12, .Lnext
    ldp x13, x14, [x12]
    ldp x15, x16, [x12, #16]
    ldp x17, x2, [x12, #32]
    ldp x3, x4, [x12, #48]
    orr x13, x13, x14
    orr x15, x15, x16
    orr x17, x17, x2
    orr x3, x3, x4
    orr x13, x13, x15
    orr x17, x17, x3
    orr x13, x13, x17
    cbnz x13, .Lfalse
.Lnext:
    add x10, x10, #8
    cmp x10, #64
    b.ne .Lloop
    mov w0, #1
    ret
.Lfalse:
    mov w0, wzr
    ret
    .size isNodeCollapsible, .-isNodeCollapsible
