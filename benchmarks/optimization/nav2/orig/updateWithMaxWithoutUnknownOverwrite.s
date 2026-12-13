    .text
    .globl updateWithMaxWithoutUnknownOverwrite
    .p2align 2
    .type updateWithMaxWithoutUnknownOverwrite,%function
updateWithMaxWithoutUnknownOverwrite:
    paciasp 
    stp x29, x30, [sp, #-80]!
    mov x29, sp
    stp x19, x20, [sp, #16]
    mov x19, x0
    ldrb w0, [x0, #137]
    tbnz w0, #0, .LupdateWithMaxWithoutUnknownOverwrite_2c
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #80
    autiasp 
    ret 
.LupdateWithMaxWithoutUnknownOverwrite_2c:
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
    b.ge .LupdateWithMaxWithoutUnknownOverwrite_c8
    madd w9, w21, w0, w22
    sub w2, w24, w22
.LupdateWithMaxWithoutUnknownOverwrite_70:
    add w1, w2, w9
    cmp w24, w22
    b.lt .LupdateWithMaxWithoutUnknownOverwrite_88
    b .LupdateWithMaxWithoutUnknownOverwrite_b8
.LupdateWithMaxWithoutUnknownOverwrite_80:
    cmp w9, w1
    b.eq .LupdateWithMaxWithoutUnknownOverwrite_b8
.LupdateWithMaxWithoutUnknownOverwrite_88:
    ldr x6, [x19, #272]
    mov w7, w1
    ldrb w6, [x6, w1, uxtw]
    add w1, w1, #1
    cmp w6, #255
    b.eq .LupdateWithMaxWithoutUnknownOverwrite_80
    ldrb w8, [x20, x7]
    cmp w8, w6
    b.hs .LupdateWithMaxWithoutUnknownOverwrite_80
    strb w6, [x20, x7]
    cmp w9, w1
    b.ne .LupdateWithMaxWithoutUnknownOverwrite_88
.LupdateWithMaxWithoutUnknownOverwrite_b8:
    add w21, w21, #1
    add w9, w9, w0
    cmp w23, w21
    b.ne .LupdateWithMaxWithoutUnknownOverwrite_70
.LupdateWithMaxWithoutUnknownOverwrite_c8:
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldr x25, [sp, #64]
    ldp x29, x30, [sp], #80
    autiasp 
    ret 
    .size updateWithMaxWithoutUnknownOverwrite, .-updateWithMaxWithoutUnknownOverwrite
