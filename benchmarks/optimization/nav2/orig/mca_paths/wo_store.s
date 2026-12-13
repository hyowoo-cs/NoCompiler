.L:
ldr x6, [x19, #272]
mov w7, w1
ldrb w6, [x6, w1, uxtw]
add w1, w1, #1
cmp w6, #255
b.eq .L
ldrb w8, [x20, x7]
cmp w8, w6
b.hs .L
strb w6, [x20, x7]
cmp w9, w1
b.ne .L
.E:
