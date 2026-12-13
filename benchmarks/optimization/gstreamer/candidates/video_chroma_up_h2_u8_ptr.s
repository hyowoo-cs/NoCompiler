// video_chroma_up_h2_u8 (pointer variant): the original indexes p with a 32-bit counter sign-extended per
// access (gint i); this one walks a 64-bit pointer q = p + 4*(i+1) (pixel i+1), same loads and stores in the
// same order, and shares t = a + b + 2 between the filters (3a + b + 2) >> 2 = (t + 2a) >> 2 and
// (a + 3b + 2) >> 2 = (t + 2b) >> 2. Precondition: width < 2^28 (no wrap of the original's 32-bit index).
    .text
    .globl video_chroma_up_h2_u8
video_chroma_up_h2_u8:
    cmp w2, #3
    b.lt .Lcu_ret
    ldrb w11, [x1, #3]
    ldrb w12, [x1, #2]
    sub w8, w2, #1
    add x9, x1, #8
    mov w10, #1
.Lcu_loop:
    ldrb w14, [x9, #3]
    ldrb w17, [x9, #2]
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
    cmp x10, x8
    strb w15, [x9, #3]
    strb w16, [x9, #2]
    strb w3, [x9, #-1]
    strb w4, [x9, #-2]
    add x9, x9, #8
    mov w11, w14
    mov w12, w17
    b.lo .Lcu_loop
.Lcu_ret:
    ret
