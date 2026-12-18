.text
    orr w5, w18, w5, lsl #16
    str w5, [x11]
    bfi w4, w6, #16, #16
    str w4, [x11, #4]
