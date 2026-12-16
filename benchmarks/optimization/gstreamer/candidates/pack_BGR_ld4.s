// Replacement for the 16-pixel path at 0xa4e58 in libgstvideo 1.28.10.
.text
    ands x11, x8, #15
    mov w13, #16
    csel x13, x13, x11, eq
    sub x11, x8, x13
    add x14, x2, #1
    mov x15, x11
.Lloop:
    ld4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    subs x15, x15, #16
    mov v4.16b, v2.16b
    mov v5.16b, v1.16b
    mov v6.16b, v0.16b
    st3 {v4.16b, v5.16b, v6.16b}, [x12], #48
    b.ne .Lloop
    b .Lremainder
.org 0x80
.Lremainder:
