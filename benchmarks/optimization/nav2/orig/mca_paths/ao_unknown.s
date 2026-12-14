.L:
ldr x6, [x20, #272]
ldrb w6, [x6, w1, uxtw]
mov w8, w1
add w1, w1, #1
cmp w6, #255
b.eq .L
ldrb w9, [x19, x8]
add w7, w9, w6
cmp w9, #255
b.ne .L
strb w6, [x19, x8]
cmp w10, w1
b.ne .L
.E:
