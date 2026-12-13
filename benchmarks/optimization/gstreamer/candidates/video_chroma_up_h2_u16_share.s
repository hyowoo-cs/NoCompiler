// video_chroma_up_h2_u16 (libgstvideo, 0x8d288, 156 bytes): the 16-bit MAKE_UPSAMPLE_H2, as the u8 share
// candidate: the filters (3a + b + 2) >> 2 and (a + 3b + 2) >> 2 share t = a + b + 2 (t + 2a, t + 2b with
// add ..., lsl #1), 6 ALU ops per channel instead of 8. The same loads, stores (in the same order), addresses
// and loop; x0 at the return is the original's (3 * the last w14).
    .text
    .globl video_chroma_up_h2_u16
video_chroma_up_h2_u16:
    cmp w2, #3
    b.lt .Lc16_ret
    ldrh w11, [x1, #6]
    ldrh w12, [x1, #4]
    sub w8, w2, #1
    mov w9, #11
    mov w10, #1
.Lc16_loop:
    sub w13, w9, #1
    ldrh w14, [x1, w9, sxtw #1]
    ldrh w18, [x1, w13, sxtw #1]
    sub w16, w9, #7
    add x10, x10, #2
    add w15, w11, w14
    add w17, w12, w18
    add w15, w15, #2
    add w17, w17, #2
    add w3, w15, w11, lsl #1
    add w4, w17, w12, lsl #1
    add w15, w15, w14, lsl #1
    add w17, w17, w18, lsl #1
    lsr w3, w3, #2
    lsr w4, w4, #2
    lsr w15, w15, #2
    lsr w17, w17, #2
    add x16, x1, w16, uxtw #1
    strh w15, [x1, w9, sxtw #1]
    cmp x10, x8
    strh w17, [x1, w13, sxtw #1]
    add w9, w9, #8
    mov w11, w14
    mov w12, w18
    strh w3, [x16, #6]
    strh w4, [x16, #4]
    b.lo .Lc16_loop
.Lc16_end:
    add w0, w14, w14, lsl #1
.Lc16_ret:
    ret
