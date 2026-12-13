.L:
ldrb w10, [x6, w1, uxtw]
mov w7, w1
add w1, w1, #1
cmp w10, #255
b.eq .L
ldrb w8, [x20, x7]
cmp w8, w10
b.hs .L
strb w10, [x20, x7]
cmp w9, w1
b.ne .L
.E:
