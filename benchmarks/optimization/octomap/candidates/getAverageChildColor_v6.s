// Load child pointers in pairs. A red byte other than 255 proves the child is colored.
// Check green and blue out of line. For eight colored children use shifts for /8.
    .text
    .globl getAverageChildColor
    .p2align 2
    .type getAverageChildColor,%function
getAverageChildColor:
    ldr x12, [x0]
    cbz x12, .LgetAverageChildColor_220
    ldp x10, x15, [x12]
    cbz x10, .LgetAverageChildColor_38
    ldrb w9, [x10, #12]
    ldrb w8, [x10, #13]
    ldrb w10, [x10, #14]
    cmp w9, #255
    b.eq .Ltest0
.LgetAverageChildColor_54:
    mov w11, #1
.Lload1:
    cbz x15, .LgetAverageChildColor_9c
.LgetAverageChildColor_60:
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.eq .Lwhite0
.LgetAverageChildColor_8c:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_9c:
    ldp x15, x17, [x12, #16]
    cbz x15, .LgetAverageChildColor_e0
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.eq .Lwhite1
.LgetAverageChildColor_d0:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_e0:
    cbz x17, .LgetAverageChildColor_124
    ldrb w14, [x17, #12]
    ldrb w13, [x17, #13]
    ldrb w15, [x17, #14]
    cmp w14, #255
    b.eq .Lwhite2
.LgetAverageChildColor_114:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_124:
    ldp x15, x17, [x12, #32]
    cbz x15, .LgetAverageChildColor_168
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.eq .Lwhite3
.LgetAverageChildColor_158:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_168:
    cbz x17, .LgetAverageChildColor_1ac
    ldrb w14, [x17, #12]
    ldrb w13, [x17, #13]
    ldrb w15, [x17, #14]
    cmp w14, #255
    b.eq .Lwhite4
.LgetAverageChildColor_19c:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_1ac:
    ldp x15, x17, [x12, #48]
    cbz x15, .LgetAverageChildColor_1f0
    ldrb w14, [x15, #12]
    ldrb w13, [x15, #13]
    ldrb w15, [x15, #14]
    cmp w14, #255
    b.eq .Lwhite5
.LgetAverageChildColor_1e0:
    add w9, w9, w14
    add w8, w8, w13
    add w10, w10, w15
    add w11, w11, #1
.LgetAverageChildColor_1f0:
    cbz x17, .LgetAverageChildColor_21c
    ldrb w13, [x17, #12]
    ldrb w12, [x17, #13]
    ldrb w14, [x17, #14]
    cmp w13, #255
    b.eq .Ltest7
.LgetAverageChildColor_234:
    add w9, w9, w13
    add w8, w8, w12
    add w10, w10, w14
    add w11, w11, #1
.LgetAverageChildColor_244:
    cmp w11, #8
    b.eq .Leight
    udiv w10, w10, w11
    udiv w12, w8, w11
    udiv w9, w9, w11
.LgetAverageChildColor_250:
    lsl w0, w10, #16
    bfi w0, w12, #8, #8
    bfxil w0, w9, #0, #8
    ret
.Leight:
    lsr w0, w10, #3
    lsl w0, w0, #16
    ubfx w12, w8, #3, #8
    bfi w0, w12, #8, #8
    bfxil w0, w9, #3, #8
    ret
.Ltest0:
    cmp w8, #255
    b.ne .LgetAverageChildColor_54
    cmp w10, #255
    b.ne .LgetAverageChildColor_54
.LgetAverageChildColor_38:
    mov w10, wzr
    mov w11, wzr
    mov w8, wzr
    mov w9, wzr
    b .Lload1
.Ltest7:
    cmp w12, #255
    b.ne .LgetAverageChildColor_234
    cmp w14, #255
    b.ne .LgetAverageChildColor_234
.LgetAverageChildColor_21c:
    cbnz w11, .LgetAverageChildColor_244
.LgetAverageChildColor_220:
    mov w0, #0xffffff
    ret
.Lwhite0:
    cmp w13, #255
    b.ne .LgetAverageChildColor_8c
    cmp w15, #255
    b.eq .LgetAverageChildColor_9c
    b .LgetAverageChildColor_8c
.Lwhite1:
    cmp w13, #255
    b.ne .LgetAverageChildColor_d0
    cmp w15, #255
    b.eq .LgetAverageChildColor_e0
    b .LgetAverageChildColor_d0
.Lwhite2:
    cmp w13, #255
    b.ne .LgetAverageChildColor_114
    cmp w15, #255
    b.eq .LgetAverageChildColor_124
    b .LgetAverageChildColor_114
.Lwhite3:
    cmp w13, #255
    b.ne .LgetAverageChildColor_158
    cmp w15, #255
    b.eq .LgetAverageChildColor_168
    b .LgetAverageChildColor_158
.Lwhite4:
    cmp w13, #255
    b.ne .LgetAverageChildColor_19c
    cmp w15, #255
    b.eq .LgetAverageChildColor_1ac
    b .LgetAverageChildColor_19c
.Lwhite5:
    cmp w13, #255
    b.ne .LgetAverageChildColor_1e0
    cmp w15, #255
    b.eq .LgetAverageChildColor_1f0
    b .LgetAverageChildColor_1e0
    .size getAverageChildColor, .-getAverageChildColor
