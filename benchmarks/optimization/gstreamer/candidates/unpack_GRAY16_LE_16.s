.text
.Lstart:
    mov v3.16b, v2.16b
.Lloop:
    ldr q1, [x13], #16
    ldr q5, [x13], #16
    subs x14, x14, #16
    st4 {v0.8h, v1.8h, v2.8h, v3.8h}, [x15], #64
    mov v1.16b, v5.16b
    st4 {v0.8h, v1.8h, v2.8h, v3.8h}, [x15], #64
    b.ne .Lloop
    b .Lexit
    .org 0x44
.Lexit:
