.text
// Shift the combined two-plane mask in one operation.
    mov w10, #0x10001
    sxtw x2, w2
    lsl w0, w10, w0
