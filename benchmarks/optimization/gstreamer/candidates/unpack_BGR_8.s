.text
.Lloop:
    ld3 {v3.8b, v4.8b, v5.8b}, [x15], #24
    adds x14, x14, #8
    fmov d1, d5
    fmov d2, d4
    st4 {v0.8b, v1.8b, v2.8b, v3.8b}, [x13], #32
    b.eq .Lexit
    b .Lloop
.Lexit:
