// video_chroma_up_h2_u8: same loads, stores, addresses and loop as the original; the two filters
// (3a + b + 2) >> 2 and (a + 3b + 2) >> 2 share t = a + b + 2 (then t + 2a, t + 2b: add with lsl #1),
// 6 ALU ops per channel instead of 8. Temporaries x3/x4 instead of x0/x2; x0 at return is
// the original's (3 * the last byte 3 loaded), set once after the loop (the checked result register).
    .text
    .globl video_chroma_up_h2_u8
video_chroma_up_h2_u8:
    cmp w2, #3
    b.lt .Lcu_ret
    ldrb w11, [x1, #3]
    ldrb w12, [x1, #2]
    sub w8, w2, #1
    mov w9, #11
    mov w10, #1
.Lcu_loop:
    sub w13, w9, #1
    ldrb w14, [x1, w9, sxtw]
    ldrb w17, [x1, w13, sxtw]
    sub w18, w9, #7
    add x10, x10, #2
    add w15, w11, w14
    add w16, w12, w17
    add w15, w15, #2
    add w16, w16, #2
    add w3, w15, w11, lsl #1
    add w4, w16, w12, lsl #1
    add w15, w15, w14, lsl #1
    add w16, w16, w17, lsl #1
    lsr w3, w3, #2
    lsr w4, w4, #2
    lsr w15, w15, #2
    lsr w16, w16, #2
    add x18, x1, x18
    strb w15, [x1, w9, sxtw]
    cmp x10, x8
    strb w16, [x1, w13, sxtw]
    add w9, w9, #8
    mov w11, w14
    mov w12, w17
    strb w3, [x18, #3]
    strb w4, [x18, #2]
    b.lo .Lcu_loop
    add w0, w14, w14, lsl #1
.Lcu_ret:
    ret
