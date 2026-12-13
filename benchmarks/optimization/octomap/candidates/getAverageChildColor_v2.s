// ColorOcTreeNode::getAverageChildColor() const — candidate v2: the compiler's code for the 8 children
// unchanged; only the tail differs. The compiler divides the sums r, g, b (each <= 8*255) by the count
// c (1..8) with three udiv, which serialize on the divider. Here one udiv gives m = (65535 + c) / c =
// ceil(65536 / c) and x / c = (x * m) >> 16, exact for x <= 2040, c <= 8 ((m*c - 65536) * 2040 < 65536).
// The white result (no coloured child) keeps the compiler's tail at .._250.
    .text
    .globl getAverageChildColor
    .p2align 2
    .type getAverageChildColor,%function
getAverageChildColor:
    ldr x12, [x0]
    cbz x12, .LgetAverageChildColor_220
    ldr x10, [x12]
    cbz x10, .LgetAverageChildColor_38
    ldrb w9, [x10, #12]
    ldrb w8, [x10, #13]
    cmp w9, #255
    b.ne .LgetAverageChildColor_50
    cmp w8, #255
    b.ne .LgetAverageChildColor_50
    ldrb w10, [x10, #14]
    cmp w10, #255
    b.ne .LgetAverageChildColor_54
    mov w10, wzr
.LgetAverageChildColor_38:
    mov w11, wzr
    mov w8, wzr
    mov w9, wzr
    ldr x15, [x12, #8]
    cbnz x15, .LgetAverageChildColor_60
    b .LgetAverageChildColor_9c
.LgetAverageChildColor_50:
    ldrb w10, [x10, #14]
.LgetAverageChildColor_54:
    mov w11, #1
    ldr x15, [x12, #8]
    cbz x15, .LgetAverageChildColor_9c
.LgetAverageChildColor_60:
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    cmp w14, #255
    b.ne .LgetAverageChildColor_88
    cmp w13, #255
    b.ne .LgetAverageChildColor_88
    ldrb w15, [x15, #14]
    cmp w15, #255
    b.ne .LgetAverageChildColor_8c
    b .LgetAverageChildColor_9c
.LgetAverageChildColor_88:
    ldrb w15, [x15, #14]
.LgetAverageChildColor_8c:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_9c:
    ldr x15, [x12, #16]
    cbz x15, .LgetAverageChildColor_e0
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    cmp w14, #255
    b.ne .LgetAverageChildColor_cc
    cmp w13, #255
    b.ne .LgetAverageChildColor_cc
    ldrb w15, [x15, #14]
    cmp w15, #255
    b.ne .LgetAverageChildColor_d0
    b .LgetAverageChildColor_e0
.LgetAverageChildColor_cc:
    ldrb w15, [x15, #14]
.LgetAverageChildColor_d0:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_e0:
    ldr x15, [x12, #24]
    cbz x15, .LgetAverageChildColor_124
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    cmp w14, #255
    b.ne .LgetAverageChildColor_110
    cmp w13, #255
    b.ne .LgetAverageChildColor_110
    ldrb w15, [x15, #14]
    cmp w15, #255
    b.ne .LgetAverageChildColor_114
    b .LgetAverageChildColor_124
.LgetAverageChildColor_110:
    ldrb w15, [x15, #14]
.LgetAverageChildColor_114:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_124:
    ldr x15, [x12, #32]
    cbz x15, .LgetAverageChildColor_168
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    cmp w14, #255
    b.ne .LgetAverageChildColor_154
    cmp w13, #255
    b.ne .LgetAverageChildColor_154
    ldrb w15, [x15, #14]
    cmp w15, #255
    b.ne .LgetAverageChildColor_158
    b .LgetAverageChildColor_168
.LgetAverageChildColor_154:
    ldrb w15, [x15, #14]
.LgetAverageChildColor_158:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_168:
    ldr x15, [x12, #40]
    cbz x15, .LgetAverageChildColor_1ac
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    cmp w14, #255
    b.ne .LgetAverageChildColor_198
    cmp w13, #255
    b.ne .LgetAverageChildColor_198
    ldrb w15, [x15, #14]
    cmp w15, #255
    b.ne .LgetAverageChildColor_19c
    b .LgetAverageChildColor_1ac
.LgetAverageChildColor_198:
    ldrb w15, [x15, #14]
.LgetAverageChildColor_19c:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_1ac:
    ldr x15, [x12, #48]
    cbz x15, .LgetAverageChildColor_1f0
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    cmp w14, #255
    b.ne .LgetAverageChildColor_1dc
    cmp w13, #255
    b.ne .LgetAverageChildColor_1dc
    ldrb w15, [x15, #14]
    cmp w15, #255
    b.ne .LgetAverageChildColor_1e0
    b .LgetAverageChildColor_1f0
.LgetAverageChildColor_1dc:
    ldrb w15, [x15, #14]
.LgetAverageChildColor_1e0:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_1f0:
    ldr x14, [x12, #56]
    cbz x14, .LgetAverageChildColor_21c
    ldrb w13, [x14, #12]
    ldrb w12, [x14, #13]
    cmp w13, #255
    b.ne .LgetAverageChildColor_230
    cmp w12, #255
    b.ne .LgetAverageChildColor_230
    ldrb w14, [x14, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_234
.LgetAverageChildColor_21c:
    cbnz w11, .LgetAverageChildColor_244
.LgetAverageChildColor_220:
    mov w8, #255
    mov w12, #255
    mov w9, #255
    b .LgetAverageChildColor_250
.LgetAverageChildColor_230:
    ldrb w14, [x14, #14]
.LgetAverageChildColor_234:
    add w9, w9, w13
    add w8, w8, w12
    add w10, w10, w14
    add w11, w11, #1
.LgetAverageChildColor_244:
    mov w1, #65535
    add w1, w1, w11
    udiv w1, w1, w11
    mul w9, w9, w1
    mul w12, w8, w1
    mul w8, w10, w1
    and w0, w8, #0xffff0000
    lsr w12, w12, #16
    bfi w0, w12, #8, #8
    bfxil w0, w9, #16, #8
    ret
.LgetAverageChildColor_250:
    lsl w0, w8, #16
    bfi w0, w12, #8, #8
    bfxil w0, w9, #0, #8
    ret 
    .size getAverageChildColor, .-getAverageChildColor
