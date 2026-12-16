.text
    adds	x15, x15, x17
    add	x0, x15, x11
    csel	x0, x0, x15, mi
    asr	x0, x0, #31
    add	w16, w16, w0, lsr #31
    and	w13, w13, w0
    cmp	w16, w13
    asr	w0, w0, w14
    cinc	w0, w0, lt
    add	w0, w0, w5
    ldp	w13, w5, [x1, #16]
    smull	x16, w13, w0
    neg	w5, w5
    cmp	w0, w10
    ccmp	w13, w0, #0, eq
    cset	w0, eq
    cmp	x16, #0
    lsl	x13, x7, x5
    sub	w13, w13, #1
    csel	x14, x9, x8, ge
    asr	w15, w13, #1
