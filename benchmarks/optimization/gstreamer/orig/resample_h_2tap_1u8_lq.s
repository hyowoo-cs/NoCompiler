// _backup_video_orc_resample_h_2tap_1u8_lq (video-orc-dist.c; the C version ORC runs because neon64 has no rule for ldreslinb), libgstvideo-1.0.so.0.2810.0 at 0xe3260 (88 bytes), as compiled.
    .text
    .globl _backup_video_orc_resample_h_2tap_1u8_lq
_backup_video_orc_resample_h_2tap_1u8_lq:
    ldr w8, [x0, #8]
    cmp w8, #1
    b.lt .Lr2_54
    ldr x9, [x0, #24]
    ldr x10, [x0, #56]
    mov w13, #256
    ldr w11, [x0, #632]
    ldr w12, [x0, #636]
.Lr2_20:
    asr w14, w11, #16
    ubfx w15, w11, #8, #8
    subs x8, x8, #1
    add w11, w11, w12
    add x14, x10, w14, sxtw
    sub w17, w13, w15
    ldrb w16, [x14, #1]
    ldrb w14, [x14]
    mul w15, w15, w16
    madd w14, w17, w14, w15
    lsr w14, w14, #8
    strb w14, [x9], #1
    b.ne .Lr2_20
.Lr2_54:
    ret
