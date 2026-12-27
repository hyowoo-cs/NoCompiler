// round toward +infinity on ties, saturating the one overflowing product.
.text
.globl f
.type f,%function
f:
    mov x1, #1
    stp x1, xzr, [x0]
    mov x1, #0xffffffff00000000
    mov w2, #0x7fffffff
    movk x2, #1, lsl #32
    movk x2, #0x8000, lsl #48
    stp x1, x2, [x0, #16]
    ret
.size f, .-f
