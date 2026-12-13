// OcTreeBaseImpl<OcTreeNode,AbstractOccupancyOcTree>::isNodeCollapsible(const OcTreeNode*) const — candidate v8.
// x1 = node; node layout {OcTreeNode** children; float value}. Returns w0 = collapsible.
// The compiler's code except one thing: in the loop over children 1..7, nodeHasChildren(c) (c->children
// non-null and one of its 8 pointers non-null) reads the 8 pointers with 4 ldp + 7 orr and one branch
// instead of 8 dependent load/branch pairs. Order of checks, loads and the value compare as compiled.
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
.LisNodeCollapsible_68:
    ldr x11, [x8, x10]
    cbz x11, .LisNodeCollapsible_58
    ldr x12, [x11]
    cbz x12, .LisNodeCollapsible_b8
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
.LisNodeCollapsible_b8:
    ldr s0, [x9, #8]
    ldr s1, [x11, #8]
    fcmp s0, s1
    b.ne .LisNodeCollapsible_58
    add x10, x10, #8
    cmp x10, #64
    b.ne .LisNodeCollapsible_68
    b .LisNodeCollapsible_5c
    .size isNodeCollapsible, .-isNodeCollapsible
