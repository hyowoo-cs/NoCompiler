// CostmapLayer::updateWithOverwrite, the region [0xedde0, 0xede30) of libnav2_costmap_2d_core.so (after
// the two PLT accessor calls: x20 = master_grid.getCharMap(), w0 = getSizeInCellsX(), x19 = this,
// w24/w21/w22/w23 = min_i/min_j/max_i/max_j). The same test as the original (store c unless c == 255);
// costmap_ (this + 272) is loaded once before the loops instead of once per cell: precondition,
// [this + 272, +8) is outside [master, master + 2^32).
    .text
    .globl updateWithOverwrite_region
    .p2align 2
updateWithOverwrite_region:
    // one word of padding, run once per call, so the row loop falls through to 0xede30
    nop
    cmp w21, w23
    b.ge .Lo_exit
    ldr x6, [x19, #272]
    madd w7, w21, w0, w22
    sub w2, w24, w22
.Lo_row:
    add w1, w2, w7
    cmp w24, w22
    b.ge .Lo_next
.Lo_cell:
    ldrb w10, [x6, w1, uxtw]
    cmp w10, #255
    b.eq .Lo_skip
    strb w10, [x20, w1, uxtw]
.Lo_skip:
    add w1, w1, #1
    cmp w1, w7
    b.ne .Lo_cell
.Lo_next:
    add w21, w21, #1
    add w7, w7, w0
    cmp w23, w21
    b.ne .Lo_row
.Lo_exit:  // = 0xede30, the original's epilogue (the region is [0xedde0, 0xede30))
