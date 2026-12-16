.text
.Lstart:
    ldr w8, [x20, #20]
    ldrb w9, [x20, #24]
    add w21, w21, #1
    sub w11, w8, #1
    lsr w9, w9, w11
    str w11, [x20, #20]
    tbz w9, #0, .Lstart - 0x10
    b .Ldone
    .org 0x2c
.Ldone:
