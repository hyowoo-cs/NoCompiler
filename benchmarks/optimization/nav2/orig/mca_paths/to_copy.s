.L:
ldr x6, [x19, #272]
ldrb w6, [x6, w1, uxtw]
strb w6, [x20, w1, uxtw]
add w1, w1, #1
cmp w1, w7
b.ne .L
.E:
