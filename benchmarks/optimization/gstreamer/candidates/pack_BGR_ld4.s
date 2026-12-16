.text
// Keep the original shifted input address and table registers.
    add x14, x2, #1
    mov x15, x11
.Lloop:
    ld4 {v16.16b, v17.16b, v18.16b, v19.16b}, [x14], #64
    subs x15, x15, #16
    mov v19.16b, v17.16b
    mov v20.16b, v16.16b
    st3 {v18.16b, v19.16b, v20.16b}, [x12], #48
    b.ne .Lloop
    b .Lexit
    .org 0x40
.Lexit:
