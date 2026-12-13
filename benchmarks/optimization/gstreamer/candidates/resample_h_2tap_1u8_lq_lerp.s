// _backup_video_orc_resample_h_2tap_1u8_lq: ((256 - f) * a + f * b) >> 8 computed as a + ((f * (b - a)) asr 8)
// (the same value: 256a + f(b - a) >= 0 and 256a is a multiple of 256): one multiply instead of mul + madd,
// no 256 - f. The store is a plain strb plus an add (the post-index strb is 3 uops). Same loads, stores
// and loop.
    .text
    .globl _backup_video_orc_resample_h_2tap_1u8_lq
_backup_video_orc_resample_h_2tap_1u8_lq:
    ldr w8, [x0, #8]
    cmp w8, #1
    b.lt .Lr2_ret
    ldr x9, [x0, #24]
    ldr x10, [x0, #56]
    ldr w11, [x0, #632]
    ldr w12, [x0, #636]
.Lr2_loop:
    asr w14, w11, #16
    ubfx w15, w11, #8, #8
    subs x8, x8, #1
    add w11, w11, w12
    add x14, x10, w14, sxtw
    ldrb w16, [x14, #1]
    ldrb w14, [x14]
    sub w16, w16, w14
    mul w15, w15, w16
    add w14, w14, w15, asr #8
    strb w14, [x9]
    add x9, x9, #1
    b.ne .Lr2_loop
.Lr2_ret:
    ret
