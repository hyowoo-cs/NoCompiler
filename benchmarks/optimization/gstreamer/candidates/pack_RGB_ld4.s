.text
    add x14, x2, #1
    mov x15, x11
.Lloop:
    ld4 {v16.16b, v17.16b, v18.16b, v19.16b}, [x14], #64
    subs x15, x15, #16
    st3 {v16.16b, v17.16b, v18.16b}, [x12], #48
    b.ne .Lloop
    b .Lexit
    .org 0x40
.Lexit:
