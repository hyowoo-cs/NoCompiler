.text
    ldp x5, x1, [sp, #208]
    ldr w14, [x1, x15, lsl #2]
    lsl x0, x15, #2
    orr x0, x0, #4
    ldrsw x11, [x5, x15, lsl #2]
    ldr w1, [x1, x0]
    ldrsw x0, [x5, x0]
