.text
.Lloop:
    ld3 {v3.16b, v4.16b, v5.16b}, [x13], #48
    subs x15, x15, #16
    mov v1.16b, v5.16b
    mov v2.16b, v4.16b
    st4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    b.ne .Lloop
    nop
