    .text
    .globl updateWithTrueOverwrite
    .p2align 2
updateWithTrueOverwrite:
    paciasp
    stp x29, x30, [sp, #-80]!
    mov x29, sp
    stp x19, x20, [sp, #16]
    mov x19, x0
    ldrb w0, [x0, #137]
    tbz w0, #0, .Ledd24
    ldr x0, [x19, #272]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    str x25, [sp, #64]
    cbz x0, .Lthrow
    mov x25, x1
    mov w21, w3
    mov w23, w5
    mov w24, w2
    mov w22, w4
    mov x0, x1
    bl _ZNK15nav2_costmap_2d9Costmap2D10getCharMapEv
    mov x20, x0
    mov x0, x25
    bl _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsXEv
    cmp w21, w23
    b.ge .Ledd18
    madd w7, w21, w0, w22
    sub w2, w24, w22
    nop
.Ledce0:
    add w1, w2, w7
    cmp w24, w22
    b.ge .Ledd08
    nop
.Ledcf0:
    ldr x6, [x19, #272]
    ldrb w6, [x6, w1, uxtw]
    strb w6, [x20, w1, uxtw]
    add w1, w1, #1
    cmp w1, w7
    b.ne .Ledcf0
.Ledd08:
    add w21, w21, #1
    add w7, w7, w0
    cmp w23, w21
    b.ne .Ledce0
.Ledd18:
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldr x25, [sp, #64]
.Ledd24:
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #80
    autiasp
    ret
.Lthrow:
    brk #0
