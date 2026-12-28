.text
    cmp w0, #0
    b.le .Ldone
    ldp w5, w6, [x1, #4]
    ldr w14, [x1, #12]
    ldr s0, [x1, #16]
    ldr w10, [x1, #20]
    ldp w7, w17, [x1, #24]
    fmov s1, w17
    ldp w8, w17, [x1, #32]
    fmov s2, w17
    ldp w9, w15, [x1, #40]
    ldr w16, [x1, #48]
    neg w8, w8
    neg w9, w9
    neg w10, w10
    mov x17, #1
    sub w1, w8, #1
    lsl x11, x17, x1
    sub w1, w9, #1
    lsl x12, x17, x1
    sub w1, w10, #1
    lsl x13, x17, x1

// SQrdMulH implements the saturating, rounding Q31 product.
// The second rounding step subtracts one on negative ties.
.macro scale value, xvalue, mul, shift, xshift, bias
    fmov s3, \value
    .ifdef VECTOR_RDM
    // FMOV consumes lane zero. The vector form is modeled by Arm64.decode.
    sqrdmulh v3.2s, v3.2s, v\mul\().2s
    .else
    sqrdmulh s3, s3, s\mul
    .endif
    fmov \value, s3
    cbz \shift, .Lscaled\@
    sxtw x1, \value
    sub x1, x1, \xvalue, lsr #31
    add x1, x1, \bias
    asr x1, x1, \xshift
    mov \value, w1
.Lscaled\@:
.endm

.Lloop:
    ldrsb w17, [x2], #1
    add w17, w17, w5
    lsl w17, w17, w7
    scale w17, x17, 1, w8, x8, x11
    ldrsb w18, [x3], #1
    add w18, w18, w6
    lsl w18, w18, w7
    scale w18, x18, 2, w9, x9, x12
    add w17, w17, w18
    scale w17, x17, 0, w10, x10, x13
    add w17, w17, w14
    cmp w17, w15
    csel w17, w17, w15, ge
    cmp w17, w16
    csel w17, w17, w16, le
    strb w17, [x4], #1
    subs w0, w0, #1
    b.ne .Lloop
.Ldone:
    ret
