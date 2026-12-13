    .text
    .globl vline3_orig
    .p2align 2
    .type vline3_orig,%function
vline3_orig:
    subs w9, w4, #16
    b.ge .Lvline3_orig_10
    mov w8, wzr
    b .Lvline3_orig_94
.Lvline3_orig_10:
    mov x10, xzr
    mov x8, xzr
.Lvline3_orig_18:
    ldp x12, x11, [x0]
    add x11, x11, x10
    add x12, x12, x10
    ldp q0, q1, [x11]
    ldr x11, [x0, #16]
    ldp q3, q4, [x12]
    add x11, x11, x10
    add x10, x10, #32
    ushll v2.4s, v0.4h, #1
    ldp q6, q7, [x11]
    ushll2 v0.4s, v0.8h, #1
    ushll v5.4s, v1.4h, #1
    ushll2 v1.4s, v1.8h, #1
    uaddw v2.4s, v2.4s, v3.4h
    uaddw2 v0.4s, v0.4s, v3.8h
    uaddw v3.4s, v5.4s, v4.4h
    uaddw2 v1.4s, v1.4s, v4.8h
    uaddw v2.4s, v2.4s, v6.4h
    uaddw2 v0.4s, v0.4s, v6.8h
    uaddw v3.4s, v3.4s, v7.4h
    uaddw2 v1.4s, v1.4s, v7.8h
    uqrshrn v2.4h, v2.4s, #10
    uqrshrn2 v2.8h, v0.4s, #10
    uqrshrn v0.4h, v3.4s, #10
    uqrshrn2 v0.8h, v1.4s, #10
    uqxtn v1.8b, v2.8h
    uqxtn2 v1.16b, v0.8h
    str q1, [x3, x8]
    add x8, x8, #16
    cmp x8, x9
    b.ls .Lvline3_orig_18
.Lvline3_orig_94:
    cmp w8, w4
    b.ge .Lvline3_orig_d8
    mov w8, w8
    mov w9, w4
.Lvline3_orig_a4:
    ldp x12, x10, [x0, #8]
    ldr x11, [x0]
    ldrh w11, [x11, x8, lsl #1]
    ldrh w10, [x10, x8, lsl #1]
    ldrh w12, [x12, x8, lsl #1]
    add w10, w11, w10
    add w10, w10, w12, lsl #1
    add w10, w10, #512
    lsr w10, w10, #10
    strb w10, [x3, x8]
    add x8, x8, #1
    cmp x9, x8
    b.ne .Lvline3_orig_a4
.Lvline3_orig_d8:
    ret 
    .size vline3_orig, .-vline3_orig
