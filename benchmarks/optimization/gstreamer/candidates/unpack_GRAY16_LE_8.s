.text
// Little-endian halfwords can be loaded in their final lane layout.
.Lstart:
    mov v3.16b, v2.16b
.Lloop:
    ldr q1, [x15], #16
    adds x14, x14, #8
    st4 {v0.8h, v1.8h, v2.8h, v3.8h}, [x13], #64
    b.ne .Lloop
    b .Lexit
    .org 0x20
.Lexit:
