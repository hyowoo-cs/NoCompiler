.L:
movi v2.16b, #1
ldr q0, [x6, x1]
ldr q1, [x19, x1]
add v0.16b, v0.16b, v2.16b
add v1.16b, v1.16b, v2.16b
umax v0.16b, v0.16b, v1.16b
sub v0.16b, v0.16b, v2.16b
str q0, [x19, x1]
add w1, w1, #16
add w11, w11, #1
sub w10, w9, w1
cmp w10, #16
b.hi .L
.E:
