// ColorOcTreeNode::getAverageChildColor() const — candidate v4 (fits in the original's 608 bytes).
// Children 1..6: the three colour bytes loaded at once and "all 255" (colour unset) tested by one
// cmp/ccmp/ccmp chain (w16 = 255) and one branch, instead of the compiler's tree of three compare-branches with the
// third byte loaded on two paths. Child 0 and child 7 as compiled. The division tail as in v3: when
// r, g, b < 8192 and c <= 8 (always: c counts the coloured children, the sums are at most 8 * 255),
// one udiv gives m = (65535 + c) / c = ceil(65536 / c) and x / c = (x * m) >> 16 (exact: m * c - 65536
// < c <= 8 and x * 7 < 65536); otherwise (never) the compiler's three udiv. The packing is the compiler's.
    .text
    .globl getAverageChildColor
    .p2align 2
    .type getAverageChildColor,%function
getAverageChildColor:
    mov w16, #255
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
    ldrb w15, [x15, #14]
    cmp w14, #255
    ccmp w13, w16, #0, eq
    ccmp w15, w16, #0, eq
    b.eq .LgetAverageChildColor_9c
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
    ccmp w13, w16, #0, eq
    ccmp w15, w16, #0, eq
    b.eq .LgetAverageChildColor_e0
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
    ccmp w13, w16, #0, eq
    ccmp w15, w16, #0, eq
    b.eq .LgetAverageChildColor_124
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
    ccmp w13, w16, #0, eq
    ccmp w15, w16, #0, eq
    b.eq .LgetAverageChildColor_168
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
    ccmp w13, w16, #0, eq
    ccmp w15, w16, #0, eq
    b.eq .LgetAverageChildColor_1ac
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
    ccmp w13, w16, #0, eq
    ccmp w15, w16, #0, eq
    b.eq .LgetAverageChildColor_1f0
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
