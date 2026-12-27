// Two indexed loads share the signed source index. Hoist src + 1 out of the loop.
    .text
    .globl _backup_video_orc_resample_h_2tap_1u8_lq
_backup_video_orc_resample_h_2tap_1u8_lq:
    ldr w8, [x0, #8]
    cmp w8, #1
    b.lt .Lr2_ret
    ldr x9, [x0, #24]
    ldr x10, [x0, #56]
    mov w13, #256
    add x18, x10, #1
    ldr w11, [x0, #632]
    ldr w12, [x0, #636]
.Lr2_loop:
    asr w14, w11, #16
    ubfx w15, w11, #8, #8
    subs x8, x8, #1
    add w11, w11, w12
    sub w17, w13, w15
    ldrb w16, [x18, w14, sxtw]
    ldrb w14, [x10, w14, sxtw]
    mul w15, w15, w16
    madd w14, w17, w14, w15
    lsr w14, w14, #8
    strb w14, [x9], #1
    b.ne .Lr2_loop
.Lr2_ret:
    ret
