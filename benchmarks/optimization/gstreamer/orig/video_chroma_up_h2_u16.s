// video_chroma_up_h2_u16 (libgstvideo, original, clang -O2), for llvm-mca: .Lc16_loop / .Lc16_end
    .text
video_chroma_up_h2_u16_orig:
    cmp	w2, #3
    b.lt	.Lc16_ret
    ldrh	w11, [x1, #6]
    ldrh	w12, [x1, #4]
    sub	w8, w2, #1
    mov	w9, #11
    mov	w10, #1
.Lc16_loop:
    sub	w13, w9, #1
    ldrh	w14, [x1, w9, sxtw #1]
    add	w15, w11, w11, lsl #1
    ldrh	w18, [x1, w13, sxtw #1]
    add	w17, w12, w12, lsl #1
    sub	w16, w9, #7
    add	w0, w14, w14, lsl #1
    add	w15, w15, w14
    add	x16, x1, w16, uxtw #1
    add	w2, w18, w18, lsl #1
    add	w17, w17, w18
    add	w15, w15, #2
    add	w11, w11, w0
    add	w17, w17, #2
    lsr	w15, w15, #2
    add	w12, w12, w2
    add	w11, w11, #2
    lsr	w17, w17, #2
    add	w12, w12, #2
    lsr	w11, w11, #2
    add	x10, x10, #2
    lsr	w12, w12, #2
    strh	w11, [x1, w9, sxtw #1]
    cmp	x10, x8
    strh	w12, [x1, w13, sxtw #1]
    add	w9, w9, #8
    mov	w11, w14
    mov	w12, w18
    strh	w15, [x16, #6]
    strh	w17, [x16, #4]
    b.lo	.Lc16_loop
.Lc16_end:
.Lc16_ret:
    ret
