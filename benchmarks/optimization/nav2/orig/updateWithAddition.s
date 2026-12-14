    .text
    .globl updateWithAddition
    .p2align 2
    .type updateWithAddition,%function
updateWithAddition:
    paciasp 
    stp x29, x30, [sp, #-80]!
    mov x29, sp
    stp x19, x20, [sp, #16]
    mov x20, x0
    ldrb w0, [x0, #137]
    tbnz w0, #0, .LupdateWithAddition_2c
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #80
    autiasp 
    ret 
.LupdateWithAddition_2c:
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
    mov x19, x0
    mov x0, x25
    bl _ZNK15nav2_costmap_2d9Costmap2D15getSizeInCellsXEv
    cmp w21, w23
    b.ge .LupdateWithAddition_e0
    madd w10, w21, w0, w22
    sub w2, w24, w22
    mov w11, #-4
    nop 
.LupdateWithAddition_78:
    add w1, w2, w10
    cmp w24, w22
    b.lt .LupdateWithAddition_9c
    b .LupdateWithAddition_d0
.LupdateWithAddition_88:
    cmp w7, #252
    csel w7, w7, w11, le
    strb w7, [x19, x8]
.LupdateWithAddition_94:
    cmp w10, w1
    b.eq .LupdateWithAddition_d0
.LupdateWithAddition_9c:
    ldr x6, [x20, #272]
    mov w8, w1
    ldrb w6, [x6, w1, uxtw]
    add w1, w1, #1
    cmp w6, #255
    b.eq .LupdateWithAddition_94
    ldrb w9, [x19, x8]
    add w7, w9, w6
    cmp w9, #255
    b.ne .LupdateWithAddition_88
    strb w6, [x19, x8]
    cmp w10, w1
    b.ne .LupdateWithAddition_9c
.LupdateWithAddition_d0:
    add w21, w21, #1
    add w10, w10, w0
    cmp w23, w21
    b.ne .LupdateWithAddition_78
.LupdateWithAddition_e0:
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldr x25, [sp, #64]
    ldp x29, x30, [sp], #80
    autiasp 
    ret 
    .size updateWithAddition, .-updateWithAddition
