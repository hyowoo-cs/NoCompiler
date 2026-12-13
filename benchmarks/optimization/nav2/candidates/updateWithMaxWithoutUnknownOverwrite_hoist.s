// CostmapLayer::updateWithMaxWithoutUnknownOverwrite, the region [0xedbf0, 0xedc58) of
// libnav2_costmap_2d_core.so (after the two PLT accessor calls: x20 = master_grid.getCharMap(),
// w0 = getSizeInCellsX(), x19 = this, w24/w21/w22/w23 = min_i/min_j/max_i/max_j). The same tests as the
// original (skip c == 255; store when old < c); costmap_ (this + 272) is loaded once before the loops
// instead of once per cell: precondition, [this + 272, +8) is outside [master, master + 2^32).
    .text
    .globl updateWithMaxWithoutUnknownOverwrite_region
    .p2align 2
updateWithMaxWithoutUnknownOverwrite_region:
    // three words of padding, run once per call, so the row loop falls through to 0xedc58
    nop
    nop
    nop
    cmp w21, w23
    b.ge .Lw_exit
    ldr x6, [x19, #272]
    madd w9, w21, w0, w22
    sub w2, w24, w22
.Lw_row:
    add w1, w2, w9
    cmp w24, w22
    b.ge .Lw_next
.Lw_cell:
    ldrb w10, [x6, w1, uxtw]
    mov w7, w1
    add w1, w1, #1
    cmp w10, #255
    b.eq .Lw_skip
    ldrb w8, [x20, x7]
    cmp w8, w10
    b.hs .Lw_skip
    strb w10, [x20, x7]
.Lw_skip:
    cmp w9, w1
    b.ne .Lw_cell
.Lw_next:
    add w21, w21, #1
    add w9, w9, w0
    cmp w23, w21
    b.ne .Lw_row
.Lw_exit:  // = 0xedc58, the original's epilogue (the region is [0xedbf0, 0xedc58))
