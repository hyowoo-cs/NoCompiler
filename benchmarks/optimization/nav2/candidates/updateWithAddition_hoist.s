// CostmapLayer::updateWithAddition, the region [0xedeb0, 0xedf30) of libnav2_costmap_2d_core.so (after
// the two PLT accessor calls: x19 = master_grid.getCharMap(), w0 = getSizeInCellsX(), x20 = this,
// w24/w21/w22/w23 = min_i/min_j/max_i/max_j). The original's tests and layout (skip c == 255; old == 255:
// store c; else store min(old + c, 252)); costmap_ (this + 272) is loaded once before the loops instead
// of once per cell: precondition, [this + 272, +8) is outside [master, master + 2^32).
    .text
    .globl updateWithAddition_region
    .p2align 2
updateWithAddition_region:
    // one word of padding, run once per call, so the row loop falls through to 0xedf30
    nop
    cmp w21, w23
    b.ge .La_exit
    ldr x6, [x20, #272]
    madd w10, w21, w0, w22
    sub w2, w24, w22
    mov w11, #-4
.La_row:
    add w1, w2, w10
    cmp w24, w22
    b.lt .La_cell
    b .La_next
.La_add:
    cmp w7, #252
    csel w7, w7, w11, le
    strb w7, [x19, x8]
.La_skip:
    cmp w10, w1
    b.eq .La_next
.La_cell:
    ldrb w12, [x6, w1, uxtw]
    mov w8, w1
    add w1, w1, #1
    cmp w12, #255
    b.eq .La_skip
    ldrb w9, [x19, x8]
    add w7, w9, w12
    cmp w9, #255
    b.ne .La_add
    strb w12, [x19, x8]
    cmp w10, w1
    b.ne .La_cell
.La_next:
    add w21, w21, #1
    add w10, w10, w0
    cmp w23, w21
    b.ne .La_row
.La_exit:  // = 0xedf30, the original's epilogue (the region is [0xedeb0, 0xedf30))
