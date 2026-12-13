// CostmapLayer::updateWithMax, the region [0xedb10, 0xedb74) of libnav2_costmap_2d_core.so (after the two
// PLT accessor calls: x19 = master_grid.getCharMap(), w0 = getSizeInCellsX(), x20 = this,
// w24/w21/w22/w23 = min_i/min_j/max_i/max_j). The same tests and branches as the original; costmap_
// (this + 272) is loaded once before the loops instead of once per cell (the original reloads it since
// the master store could alias it): precondition, [this + 272, +8) is outside [master, master + 2^32).
    .text
    .globl updateWithMax_region
    .p2align 2
updateWithMax_region:
    // one word of padding, run once per call, so the row loop falls through to 0xedb74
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
    mov w8, w1
    add w1, w1, #1
    cmp w10, #255
    b.eq .Lm_skip
    ldrb w7, [x19, x8]
    cmp w7, #255
    ccmp w10, w7, #2, ne
    b.ls .Lm_skip
    strb w10, [x19, x8]
.Lm_skip:
    cmp w9, w1
    b.ne .Lm_cell
.Lm_next:
    add w21, w21, #1
    add w9, w9, w0
    cmp w23, w21
    b.ne .Lm_row
.Lm_exit:  // = 0xedb74, the original's epilogue (the region is [0xedb10, 0xedb74))
