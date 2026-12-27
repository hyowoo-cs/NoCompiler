// GStreamer gst-plugins-base 1.28.10, audio-channel-mixer.c, S16 interleaved mixer. See README.md.
    .text
    .globl mix_int16_ii
    .p2align 2
    .type mix_int16_ii,%function
mix_int16_ii:
    cmp w3, #0x1
    b.lt .Lmix_int16_ii_140
    stp x24, x23, [sp, #-0x30]!
    stp x22, x21, [sp, #0x10]
    stp x20, x19, [sp, #0x20]
    ldp w10, w11, [x0]
    mov w8, wzr
    mov x9, xzr
    mov w12, w3
    mov w14, #-0x8000           // =-32768
    mov w15, #0x7fff            // =32767
    and x13, x10, #0x7ffffffe
    b .Lmix_int16_ii_44
.Lmix_int16_ii_34:
    add x9, x9, #0x1
    add w8, w8, w10
    cmp x9, x12
    b.eq .Lmix_int16_ii_134
.Lmix_int16_ii_44:
    cmp w11, #0x1
    b.lt .Lmix_int16_ii_34
    mul x16, x9, x11
    ubfiz x17, x8, #1, #32
    mov x18, xzr
    b .Lmix_int16_ii_88
.Lmix_int16_ii_5c:
    mov w3, wzr
.Lmix_int16_ii_60:
    cmn w3, #0x8, lsl #12       // =0x8000
    ldr x4, [x2]
    csel w3, w3, w14, gt
    cmp w3, w15
    add x4, x4, x18, lsl #1
    add x18, x18, #0x1
    csel w3, w3, w15, lt
    cmp x18, x11
    strh w3, [x4, x16, lsl #1]
    b.eq .Lmix_int16_ii_34
.Lmix_int16_ii_88:
    cmp w10, #0x1
    b.lt .Lmix_int16_ii_5c
    ldr x4, [x1]
    ldr x3, [x0, #0x18]
    cmp w10, #0x1
    b.ne .Lmix_int16_ii_ac
    mov x6, xzr
    mov w5, wzr
    b .Lmix_int16_ii_100
.Lmix_int16_ii_ac:
    add x7, x4, x17
    mov w5, wzr
    mov w6, wzr
    add x7, x7, #0x2
    add x19, x3, #0x8
    mov x20, x13
.Lmix_int16_ii_c4:
    ldp x21, x22, [x19, #-0x8]
    subs x20, x20, #0x2
    ldursh w23, [x7, #-0x2]
    ldrsh w24, [x7]
    add x7, x7, #0x4
    add x19, x19, #0x10
    ldr w21, [x21, x18, lsl #2]
    ldr w22, [x22, x18, lsl #2]
    madd w5, w21, w23, w5
    madd w6, w22, w24, w6
    b.ne .Lmix_int16_ii_c4
    cmp x13, x10
    add w5, w6, w5
    mov x6, x13
    b.eq .Lmix_int16_ii_128
.Lmix_int16_ii_100:
    add x4, x4, x17
    add x3, x3, x6, lsl #3
    add x4, x4, x6, lsl #1
    sub x6, x10, x6
.Lmix_int16_ii_110:
    ldr x7, [x3], #0x8
    subs x6, x6, #0x1
    ldrsh w19, [x4], #0x2
    ldr w7, [x7, x18, lsl #2]
    madd w5, w7, w19, w5
    b.ne .Lmix_int16_ii_110
.Lmix_int16_ii_128:
    add w3, w5, #0x200
    asr w3, w3, #10
    b .Lmix_int16_ii_60
.Lmix_int16_ii_134:
    ldp x20, x19, [sp, #0x20]
    ldp x22, x21, [sp, #0x10]
    ldp x24, x23, [sp], #0x30
.Lmix_int16_ii_140:
    ret
    .size mix_int16_ii, .-mix_int16_ii
