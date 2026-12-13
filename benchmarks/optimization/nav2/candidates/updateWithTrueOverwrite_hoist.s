// CostmapLayer::updateWithTrueOverwrite, the region [0xedccc, 0xedd18) of libnav2_costmap_2d_core.so
// (after the two PLT accessor calls: x20 = master_grid.getCharMap(), w0 = getSizeInCellsX(), x19 = this,
// w24/w21/w22/w23 = min_i/min_j/max_i/max_j). The same copy as the original; costmap_ (this + 272) is
// loaded once before the loops instead of once per cell: precondition, [this + 272, +8) is outside
// [master, master + 2^32).
    .text
    .globl updateWithTrueOverwrite_region
    .p2align 2
updateWithTrueOverwrite_region:
    // two words of padding, run once per call, so the row loop falls through to 0xedd18
    nop
    nop
    cmp w21, w23
    b.ge .Lt_exit
    ldr x6, [x19, #272]
    madd w7, w21, w0, w22
    sub w2, w24, w22
.Lt_row:
    add w1, w2, w7
    cmp w24, w22
    b.ge .Lt_next
.Lt_cell:
    ldrb w10, [x6, w1, uxtw]
    strb w10, [x20, w1, uxtw]
    add w1, w1, #1
    cmp w1, w7
    b.ne .Lt_cell
.Lt_next:
    add w21, w21, #1
    add w7, w7, w0
    cmp w23, w21
    b.ne .Lt_row
.Lt_exit:  // = 0xedd18, the original's epilogue (the region is [0xedccc, 0xedd18))
