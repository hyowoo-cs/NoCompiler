.text
// Load ARGB directly and order the three output registers for ST3.
    mov x14, x2
    mov x15, x11
.Lloop:
    ld4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    subs x15, x15, #16
    mov v4.16b, v3.16b
    mov v5.16b, v2.16b
    mov v6.16b, v1.16b
    st3 {v4.16b, v5.16b, v6.16b}, [x12], #48
    b.ne .Lloop
    b .Lexit
    .org 0x40
.Lexit:
