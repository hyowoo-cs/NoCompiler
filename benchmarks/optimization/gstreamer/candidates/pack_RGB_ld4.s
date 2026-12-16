.text
// Replace the 16-pixel TBL loop. The surrounding overlap and tail checks stay in use.
    mov x14, x2
    mov x15, x11
.Lloop:
    ld4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    subs x15, x15, #16
    st3 {v1.16b, v2.16b, v3.16b}, [x12], #48
    b.ne .Lloop
    b .Lexit
    .org 0x40
.Lexit:
