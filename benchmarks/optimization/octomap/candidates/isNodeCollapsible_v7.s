// OcTreeBaseImpl<OcTreeNode,AbstractOccupancyOcTree>::isNodeCollapsible(const OcTreeNode*) const — candidate v7.
// x1 = node; node layout {OcTreeNode** children; float value}. Returns w0 = collapsible.
// The compiler's code up to the loop, byte for byte (child 0 null or with children: 96% of calls on
// bench_lidar, unchanged). The loop over children 1..7: the value is compared first (same fcmp s0, s1; every
// failing check returns 0 and nothing is written, so the order of checks is free), then
// nodeHasChildren(c) = c->children && OR of its 8 pointers, read with 4 ldp + 7 orr and one branch instead
// of 8 dependent load/branch pairs. The first child's value is reloaded each iteration, as the compiler does.
    .text
    .globl isNodeCollapsible
    .p2align 2
    .type isNodeCollapsible,%function
isNodeCollapsible:
    ldr x8, [x1]
    cbz x8, .LisNodeCollapsible_58
    ldr x9, [x8]
    cbz x9, .LisNodeCollapsible_58
    ldr x10, [x9]
    cbz x10, .LisNodeCollapsible_60
    ldr x11, [x10]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #8]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #16]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #24]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #32]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #40]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #48]
    cbnz x11, .LisNodeCollapsible_58
    ldr x10, [x10, #56]
    cbz x10, .LisNodeCollapsible_60
.LisNodeCollapsible_58:
    mov w0, wzr
.LisNodeCollapsible_5c:
    ret 
.LisNodeCollapsible_60:
    mov w10, #8
    mov w0, #1
.Lloop:
    ldr x11, [x8, x10]
    cbz x11, .LisNodeCollapsible_58
    ldr s0, [x9, #8]
    ldr s1, [x11, #8]
    ldr x12, [x11]
    fcmp s0, s1
    b.ne .LisNodeCollapsible_58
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
    cbnz x13, .LisNodeCollapsible_58
.Lnext:
    add x10, x10, #8
    cmp x10, #64
    b.ne .Lloop
    ret
    .size isNodeCollapsible, .-isNodeCollapsible
