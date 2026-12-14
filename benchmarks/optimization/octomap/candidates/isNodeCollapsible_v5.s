// OcTreeBaseImpl<OcTreeNode,AbstractOccupancyOcTree>::isNodeCollapsible(const OcTreeNode*) const
// x1 = node; layout {OcTreeNode** children; float value}. w0 = 1 iff all 8 children exist, none has a
// child, and every child's value == child 0's value (fcmp s(child0), s(child i), as the compiler does).
// v5 = v4 with the 7 value tests as fcmp/b.ne (NoCompiler's relational layer has fcmp but not fccmp).
// v4: the early exits taken by 96% of calls on a LiDAR workload (node->children[0] null: 43%; child 0
// has a child, found at its first slot: 53%) are the compiler's instructions. The rest (children 1..7)
// is branch-light: 7 child pointers with ldp, one cmp/ccmp null chain, their 7 children-array pointers
// OR-ed (common: all null), the 7 value tests as one fcmp/fccmp chain, cset (v5: fcmp/b.ne). If some child 1..7 has a
// non-null children array, the compiler's loop runs (grandchild pointers OR-ed). Nothing is stored;
// every failing test returns 0, so tests may run in any order; a child's fields are read only after its
// pointer is known non-null.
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
    cbnz x10, .Lgc0
.Lrest:
    ldp x10, x11, [x8, #8]
    ldp x12, x13, [x8, #24]
    ldp x14, x15, [x8, #40]
    ldr x16, [x8, #56]
    cmp x10, #0
    ccmp x11, #0, #4, ne
    ccmp x12, #0, #4, ne
    ccmp x13, #0, #4, ne
    ccmp x14, #0, #4, ne
    ccmp x15, #0, #4, ne
    ccmp x16, #0, #4, ne
    b.eq .Lfalse
    ldr x2, [x10]
    ldr x3, [x11]
    ldr x4, [x12]
    ldr x5, [x13]
    ldr x6, [x14]
    ldr x7, [x15]
    ldr x17, [x16]
    orr x2, x2, x3
    orr x4, x4, x5
    orr x6, x6, x7
    orr x2, x2, x17
    orr x4, x4, x6
    orr x2, x2, x4
    cbnz x2, .Lslow
    ldr s0, [x9, #8]
    ldr s1, [x10, #8]
    ldr s2, [x11, #8]
    ldr s3, [x12, #8]
    ldr s4, [x13, #8]
    ldr s5, [x14, #8]
    ldr s6, [x15, #8]
    ldr s7, [x16, #8]
    fcmp s0, s1
    b.ne .Lfalse
    fcmp s0, s2
    b.ne .Lfalse
    fcmp s0, s3
    b.ne .Lfalse
    fcmp s0, s4
    b.ne .Lfalse
    fcmp s0, s5
    b.ne .Lfalse
    fcmp s0, s6
    b.ne .Lfalse
    fcmp s0, s7
    b.ne .Lfalse
    mov w0, #1
    ret
.Lgc0:
    ldr x11, [x10]
    cbnz x11, .Lfalse
    ldr x11, [x10, #8]
    ldp x12, x13, [x10, #16]
    ldp x14, x15, [x10, #32]
    ldp x16, x17, [x10, #48]
    orr x11, x11, x12
    orr x13, x13, x14
    orr x15, x15, x16
    orr x11, x11, x17
    orr x13, x13, x15
    orr x11, x11, x13
    cbnz x11, .Lfalse
    b .Lrest
.Lslow:
    ldr s0, [x9, #8]
    mov x10, #8
.Lloop:
    ldr x11, [x8, x10]
    cbz x11, .Lfalse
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
