.L:
ldr x6, [x20, #272]
mov w8, w1
ldrb w6, [x6, w1, uxtw]
add w1, w1, #1
cmp w6, #255
b.eq .L
ldrb w7, [x19, x8]
cmp w7, #255
ccmp w6, w7, #2, ne
b.ls .L
strb w6, [x19, x8]
cmp w9, w1
b.ne .L
.E:
