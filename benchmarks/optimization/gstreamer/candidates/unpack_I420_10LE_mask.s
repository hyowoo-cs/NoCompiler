// unpack_I420_10LE (libgstvideo, 0xa9d54, 308 bytes): I420_10LE -> AYUV64. The TRUNCATE_RANGE test is
// loop-invariant, so it becomes a mask in w1 (0xfc00 without the flag, 0 with it): Y | ((Y & m) >> 10) replaces
// the per-pixel tst and three csel. The chroma step (x & 1 ? 2 : 0) is ubfiz x16, x5, #1, #1 (no constant
// register). The same loads, addresses, stores and loop. x0 at the return is the original's: its last
// Y | ((Y & 0xfc00) >> 10), recomputed after the loop from the raw Y kept in w17 (the stored Y is w4), the same term.
// (A version that reads each sample with one ldrh, candidates/unpack_I420_10LE_h.s, is not provable: G10.)
    .text
    .globl unpack_I420_10LE
unpack_I420_10LE:
    cmp w7, #1
    b.lt .Lu_ret
    ldp w9, w12, [x0, #88]
    asr w10, w6, #1
    tst w1, #0x2
    ldr w14, [x0, #96]
    sxtw x11, w5
    mov x8, xzr
    mov w15, w10
    ldr w13, [x4, x9, lsl #2]
    ldr x16, [x3, x14, lsl #3]
    bfxil w15, w6, #0, #1
    ldrsw x14, [x4, x14, lsl #2]
    ldr x17, [x3, x12, lsl #3]
    mul w13, w13, w6
    ldrsw x12, [x4, x12, lsl #2]
    ldr x9, [x3, x9, lsl #3]
    csel w10, w10, w15, eq
    ldr w15, [x0, #104]
    ldp w0, w18, [x0, #108]
    sxtw x13, w13
    add x16, x16, x18
    smaddl x14, w14, w10, x16
    add x17, x17, x0
    asr w16, w5, #1
    smaddl x12, w12, w10, x17
    add x10, x13, x11, lsl #1
    add x13, x15, x9
    mov w9, w7
    sbfiz x11, x16, #1, #32
    add x13, x10, x13
    add x10, x14, x11
    add x11, x12, x11
    add x12, x13, #1
    add x13, x2, #4
    mov w14, #65535
    tst w1, #0x1
    mov w1, #0xfc00
    csel w1, w1, wzr, eq
.Lu_loop:
    and x16, x8, #0xfffffffe
    ldrb w17, [x12]
    ldurb w2, [x12, #-1]
    add x18, x11, x16
    add x16, x10, x16
    ldrb w0, [x18, #1]
    ldrb w3, [x16, #1]
    ldrb w18, [x18]
    ldrb w16, [x16]
    add x8, x8, #1
    lsl w17, w17, #14
    lsl w0, w0, #14
    lsl w3, w3, #14
    orr w17, w17, w2, lsl #6
    orr w18, w0, w18, lsl #6
    orr w16, w3, w16, lsl #6
    sturh w14, [x13, #-4]
    add x12, x12, #2
    and w0, w17, w1
    orr w4, w17, w0, lsr #10
    and w2, w18, w1
    and w3, w16, w1
    orr w18, w18, w2, lsr #10
    orr w16, w16, w3, lsr #10
    sturh w4, [x13, #-2]
    tst w5, #0x1
    strh w16, [x13, #2]
    ubfiz x16, x5, #1, #1
    csel w5, w5, wzr, eq
    strh w18, [x13]
    cmp x9, x8
    add x11, x11, x16
    add x10, x10, x16
    add x13, x13, #8
    b.ne .Lu_loop
.Lu_end:
    and w0, w17, #0xfc00
    orr w0, w17, w0, lsr #10
.Lu_ret:
    ret
