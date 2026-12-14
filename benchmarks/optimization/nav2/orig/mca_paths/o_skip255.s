.L:
ldr x6, [x20, #272]
mov w8, w1
ldrb w6, [x6, w1, uxtw]
add w1, w1, #1
cmp w6, #255
b.eq .L
cmp w9, w1
b.ne .L
.E:
