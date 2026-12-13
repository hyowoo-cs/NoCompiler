// video_chroma_up_h2_u8 (video-chroma.c, MAKE_UPSAMPLE_H2(u8)), libgstvideo-1.0.so.0.2810.0 at 0x8d1dc (156 bytes), as compiled.
    .text
    .globl video_chroma_up_h2_u8
video_chroma_up_h2_u8:
    cmp w2, #3
    b.lt .Lcu_98
    ldrb w11, [x1, #3]
    ldrb w12, [x1, #2]
    sub w8, w2, #1
    mov w9, #11
    mov w10, #1
.Lcu_1c:
    sub w13, w9, #1
    ldrb w14, [x1, w9, sxtw]
    add w15, w11, w11, lsl #1
    ldrb w17, [x1, w13, sxtw]
    add w16, w12, w12, lsl #1
    sub w18, w9, #7
    add w0, w14, w14, lsl #1
    add w15, w15, w14
    add x10, x10, #2
    add w2, w17, w17, lsl #1
    add w16, w16, w17
    add w15, w15, #2
    add w11, w11, w0
    add w16, w16, #2
    lsr w15, w15, #2
    add w12, w12, w2
    add w11, w11, #2
    lsr w16, w16, #2
    add w12, w12, #2
    lsr w11, w11, #2
    add x18, x1, x18
    lsr w12, w12, #2
    strb w11, [x1, w9, sxtw]
    cmp x10, x8
    strb w12, [x1, w13, sxtw]
    add w9, w9, #8
    mov w11, w14
    mov w12, w17
    strb w15, [x18, #3]
    strb w16, [x18, #2]
    b.lo .Lcu_1c
.Lcu_98:
    ret
