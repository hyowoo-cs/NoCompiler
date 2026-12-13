.L:
ldrb w10, [x6, w1, uxtw]
cmp w10, #255
b.eq .L
strb w10, [x20, w1, uxtw]
add w1, w1, #1
cmp w1, w7
b.ne .L
.E:
