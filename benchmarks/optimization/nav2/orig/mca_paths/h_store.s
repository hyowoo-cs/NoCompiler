.L:
ldrb w10, [x6, w1, uxtw]
mov w8, w1
add w1, w1, #1
cmp w10, #255
b.eq .L
ldrb w7, [x19, x8]
cmp w7, #255
ccmp w10, w7, #2, ne
b.ls .L
strb w10, [x19, x8]
cmp w9, w1
b.ne .L
.E:
