.text
.Lstart:
    ldr w8, [x20, #20]
    ldrb w9, [x20, #24]
    mov w22, #9
    mov w21, wzr
    sub w11, w8, #1
    lsr w9, w9, w11
    str w11, [x20, #20]
    tbnz w9, #0, .Lstart + 0x74
    b .Ldone
    .org 0x30
.Ldone:
