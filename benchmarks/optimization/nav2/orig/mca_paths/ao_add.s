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
cmp w7, #252
csel w7, w7, w11, le
strb w7, [x19, x8]
cmp w10, w1
b.eq .L
.E:
