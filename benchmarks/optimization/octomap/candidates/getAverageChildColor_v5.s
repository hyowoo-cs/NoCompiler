// ColorOcTreeNode::getAverageChildColor() const — candidate v5 (exactly the original's 608 bytes, in place).
// Per child: the three colour bytes are loaded first and tested by the compiler's three compare-branches
// (the compiler loads the third byte on two paths and has an extra unconditional branch per child); no
// coloured child returns 0xffffff directly. The division tail: when r, g, b < 8192 and c <= 8 (always:
// c counts the coloured children, the sums are at most 8 * 255), one udiv gives m = (65535 + c) / c =
// ceil(65536 / c) and x / c = (x * m) >> 16 (exact: m * c - 65536 < c <= 8 and x * 7 < 65536);
// otherwise (never) the compiler's three udiv. The quotients are packed by the compiler's instructions.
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
    ldrb w10, [x10, #14]
    cmp w9, #255
    b.ne .LgetAverageChildColor_54
    cmp w8, #255
    b.ne .LgetAverageChildColor_54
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
.LgetAverageChildColor_54:
    mov w11, #1
    ldr x15, [x12, #8]
    cbz x15, .LgetAverageChildColor_9c
.LgetAverageChildColor_60:
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_8c
    cmp w13, #255
    b.ne .LgetAverageChildColor_8c
    cmp w15, #255
    b.eq .LgetAverageChildColor_9c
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
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_d0
    cmp w13, #255
    b.ne .LgetAverageChildColor_d0
    cmp w15, #255
    b.eq .LgetAverageChildColor_e0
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
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_114
    cmp w13, #255
    b.ne .LgetAverageChildColor_114
    cmp w15, #255
    b.eq .LgetAverageChildColor_124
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
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_158
    cmp w13, #255
    b.ne .LgetAverageChildColor_158
    cmp w15, #255
    b.eq .LgetAverageChildColor_168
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
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_19c
    cmp w13, #255
    b.ne .LgetAverageChildColor_19c
    cmp w15, #255
    b.eq .LgetAverageChildColor_1ac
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
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.ne .LgetAverageChildColor_1e0
    cmp w13, #255
    b.ne .LgetAverageChildColor_1e0
    cmp w15, #255
    b.eq .LgetAverageChildColor_1f0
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
    ldrb w14, [x14, #14]
    cmp w13, #255
    b.ne .LgetAverageChildColor_234
    cmp w12, #255
    b.ne .LgetAverageChildColor_234
    cmp w14, #255
    b.ne .LgetAverageChildColor_234
.LgetAverageChildColor_21c:
    cbnz w11, .LgetAverageChildColor_244
.LgetAverageChildColor_220:
    mov w0, #0xffffff
    ret
.LgetAverageChildColor_234:
    add w9, w9, w13
    add w8, w8, w12
    add w10, w10, w14
    add w11, w11, #1
.LgetAverageChildColor_244:
    orr w13, w9, w8
    orr w13, w13, w10
    lsr w13, w13, #13
    cmp w11, #8
    ccmp w13, #0, #0, ls
    b.ne .Lslow
    mov w14, #65535
    add w14, w14, w11
    udiv w14, w14, w11
    mul w9, w9, w14
    mul w12, w8, w14
    mul w8, w10, w14
    lsr w9, w9, #16
    lsr w12, w12, #16
    lsr w8, w8, #16
.LgetAverageChildColor_250:
    lsl w0, w8, #16
    bfi w0, w12, #8, #8
    bfxil w0, w9, #0, #8
    ret
.Lslow:
    udiv w9, w9, w11
    udiv w12, w8, w11
    udiv w8, w10, w11
    b .LgetAverageChildColor_250
    .size getAverageChildColor, .-getAverageChildColor
