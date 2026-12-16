// CostmapLayer::updateWithMax scalar row/column merge at 0xedb10:0xedb74.
// Use the same zero-extended index for both buffers, then increment it on all paths.
// The pointer hoist uses the separation precondition in certs/updateWithMax_hoist.rel.
    .text
    .globl updateWithMax_region
    .p2align 2
updateWithMax_region:
    // Keep the row and cell entry addresses used by the certificate.
    nop
    cmp w21, w23
    b.ge .Lm_exit
    ldr x6, [x20, #272]
    madd w9, w21, w0, w22
    sub w2, w24, w22
.Lm_row:
    add w1, w2, w9
    cmp w24, w22
    b.ge .Lm_next
.Lm_cell:
    ldrb w10, [x6, w1, uxtw]
    cmp w10, #255
    b.eq .Lm_skip
    ldrb w7, [x19, w1, uxtw]
    cmp w7, #255
    ccmp w10, w7, #2, ne
    b.ls .Lm_skip
    strb w10, [x19, w1, uxtw]
.Lm_skip:
    add w1, w1, #1
    cmp w9, w1
    b.ne .Lm_cell
.Lm_next:
    add w21, w21, #1
    add w9, w9, w0
    cmp w23, w21
    b.ne .Lm_row
    nop  // Pad to the original epilogue address.
.Lm_exit:  // = 0xedb74, the original's epilogue (the region is [0xedb10, 0xedb74))
