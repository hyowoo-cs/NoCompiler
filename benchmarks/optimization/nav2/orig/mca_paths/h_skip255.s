.L:
ldrb w10, [x6, w1, uxtw]
mov w8, w1
add w1, w1, #1
cmp w10, #255
b.eq .L
cmp w9, w1
b.ne .L
.E:
