// OcTreeBaseImpl<OcTreeNode,AbstractOccupancyOcTree>::isNodeCollapsible(const OcTreeNode*) const
// x1 = node; layout {OcTreeNode** children; float value}. w0 = 1 iff all 8 children exist, none has a
// child, and every child's value == child 0's value (fcmp s(child0), s(child i), as the compiler does).
// v3: the 8 child pointers with 4 ldp, null test as one cmp/ccmp chain, the 8 grandchild-array pointers
// OR-ed (common case: all null), the 7 value tests as one fcmp/fccmp chain, result with cset.
// Rare case (some child has a non-null children array): the compiler's loop (with the 8 grandchild
// pointers OR-ed). Nothing is stored; every failing test returns 0, so tests may run in any order;
// a child's fields are read only after its pointer is known non-null.
    .text
    .globl isNodeCollapsible
    .p2align 2
    .type isNodeCollapsible,%function
isNodeCollapsible:
    ldr x8, [x1]
    cbz x8, .Lfalse
    ldp x9, x10, [x8]
    ldp x11, x12, [x8, #16]
    ldp x13, x14, [x8, #32]
    ldp x15, x16, [x8, #48]
    cmp x9, #0
    ccmp x10, #0, #4, ne
    ccmp x11, #0, #4, ne
    ccmp x12, #0, #4, ne
    ccmp x13, #0, #4, ne
    ccmp x14, #0, #4, ne
    ccmp x15, #0, #4, ne
    ccmp x16, #0, #4, ne
    b.eq .Lfalse
    ldr x2, [x9]
    ldr x3, [x10]
    ldr x4, [x11]
    ldr x5, [x12]
    ldr x6, [x13]
    ldr x7, [x14]
    ldr x17, [x15]
    ldr x1, [x16]
    orr x2, x2, x3
    orr x4, x4, x5
    orr x6, x6, x7
    orr x17, x17, x1
    orr x2, x2, x4
    orr x6, x6, x17
    orr x2, x2, x6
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
    fccmp s0, s2, #0, eq
    fccmp s0, s3, #0, eq
    fccmp s0, s4, #0, eq
    fccmp s0, s5, #0, eq
    fccmp s0, s6, #0, eq
    fccmp s0, s7, #0, eq
    cset w0, eq
    ret
.Lslow:
    ldr x10, [x9]
    ldr s0, [x9, #8]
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
