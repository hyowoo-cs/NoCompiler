// gst_audio_channel_mixer_mix_int16_interleaved_interleaved (libgstaudio, 0x3f050, 324 bytes): the same
// loops, loads, stores and registers, laid out so the hot paths fall through:
//  - one input channel (1 -> n upmix): the remainder loop runs once with index 0, so it is inlined as
//    ldr / ldrsh / ldr / mul (5 instructions instead of 12, no taken branch);
//  - the even-channel path (2 -> n downmix) falls from the paired loop into the rounding and the clamp
//    (no `b` to the clamp), and the second `cmp w10, #1` (the flags are still set) is dropped;
//  - the sample loop's back edge is the clamp's `b.ne`, the frame loop's is `b.ne` at its end.
    .text
    .globl mix_int16_ii
mix_int16_ii:
    cmp w3, #1
    b.lt .Lm_ret
    stp x24, x23, [sp, #-48]!
    stp x22, x21, [sp, #16]
    stp x20, x19, [sp, #32]
    ldp w10, w11, [x0]
    mov w8, wzr
    mov x9, xzr
    mov w12, w3
    mov w14, #-32768
    mov w15, #32767
    and x13, x10, #0x7ffffffe
.Lm_head:
    cmp w11, #1
    b.lt .Lm_next
    mul x16, x9, x11
    ubfiz x17, x8, #1, #32
    mov x18, xzr
.Lm_out:
    cmp w10, #1
    b.lt .Lm_zero
    ldr x4, [x1]
    ldr x3, [x0, #24]
    b.ne .Lm_gen
    add x4, x4, x17
    ldr x7, [x3]
    ldrsh w19, [x4]
    ldr w7, [x7, x18, lsl #2]
    mul w5, w7, w19
.Lm_round:
    add w3, w5, #512
    asr w3, w3, #10
.Lm_clamp:
    cmn w3, #8, lsl #12
    ldr x4, [x2]
    csel w3, w3, w14, gt
    cmp w3, w15
    add x4, x4, x18, lsl #1
    add x18, x18, #1
    csel w3, w3, w15, lt
    cmp x18, x11
    strh w3, [x4, x16, lsl #1]
    b.ne .Lm_out
.Lm_next:
    add x9, x9, #1
    add w8, w8, w10
    cmp x9, x12
    b.ne .Lm_head
    ldp x20, x19, [sp, #32]
    ldp x22, x21, [sp, #16]
    ldp x24, x23, [sp], #48
.Lm_ret:
    ret
.Lm_zero:
    mov w3, wzr
    b .Lm_clamp
.Lm_gen:
    add x7, x4, x17
    mov w5, wzr
    mov w6, wzr
    add x7, x7, #2
    add x19, x3, #8
    mov x20, x13
.Lm_pair:
    ldp x21, x22, [x19, #-8]
    subs x20, x20, #2
    ldursh w23, [x7, #-2]
    ldrsh w24, [x7]
    add x7, x7, #4
    add x19, x19, #16
    ldr w21, [x21, x18, lsl #2]
    ldr w22, [x22, x18, lsl #2]
    madd w5, w21, w23, w5
    madd w6, w22, w24, w6
    b.ne .Lm_pair
    cmp x13, x10
    add w5, w6, w5
    mov x6, x13
    b.eq .Lm_round
    add x4, x4, x17
    add x3, x3, x6, lsl #3
    add x4, x4, x6, lsl #1
    sub x6, x10, x6
.Lm_rem:
    ldr x7, [x3], #8
    subs x6, x6, #1
    ldrsh w19, [x4], #2
    ldr w7, [x7, x18, lsl #2]
    madd w5, w7, w19, w5
    b.ne .Lm_rem
    b .Lm_round
.Lm_end:
