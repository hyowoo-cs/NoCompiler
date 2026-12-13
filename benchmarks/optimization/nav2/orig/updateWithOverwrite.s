    .text
    .globl updateWithOverwrite
    .p2align 2
    .type updateWithOverwrite,%function
updateWithOverwrite:
    paciasp 
    stp x29, x30, [sp, #-80]!
    mov x29, sp
    stp x19, x20, [sp, #16]
    mov x19, x0
    ldrb w0, [x0, #137]
    tbnz w0, #0, .LupdateWithOverwrite_2c
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #80
    autiasp 
    ret 
.LupdateWithOverwrite_2c:
    mov x0, x1
    stp x21, x22, [sp, #32]
    mov w21, w3
    mov w22, w4
    stp x23, x24, [sp, #48]
    mov w23, w5
    mov w24, w2
    str x25, [sp, #64]
    mov x25, x1
    bl _ZNK15nav2_costmap_2d9Costmap2D10getCharMapEv
    mov x20, x0
    mov x0, x25
    bl _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsXEv
    cmp w21, w23
    b.ge .LupdateWithOverwrite_b0
    madd w7, w21, w0, w22
    sub w2, w24, w22
.LupdateWithOverwrite_70:
    add w1, w2, w7
    cmp w24, w22
    b.ge .LupdateWithOverwrite_a0
    nop 
.LupdateWithOverwrite_80:
    ldr x6, [x19, #272]
    ldrb w6, [x6, w1, uxtw]
    cmp w6, #255
    b.eq .LupdateWithOverwrite_94
    strb w6, [x20, w1, uxtw]
.LupdateWithOverwrite_94:
    add w1, w1, #1
    cmp w1, w7
    b.ne .LupdateWithOverwrite_80
.LupdateWithOverwrite_a0:
    add w21, w21, #1
    add w7, w7, w0
    cmp w23, w21
    b.ne .LupdateWithOverwrite_70
.LupdateWithOverwrite_b0:
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldr x25, [sp, #64]
    ldp x29, x30, [sp], #80
    autiasp 
    ret 
    .size updateWithOverwrite, .-updateWithOverwrite
