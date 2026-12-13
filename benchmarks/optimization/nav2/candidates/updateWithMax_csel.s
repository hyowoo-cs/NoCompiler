// CostmapLayer::updateWithMax, the region [0xedb10, 0xedb74) of libnav2_costmap_2d_core.so (after the two
// PLT accessor calls: x19 = master_grid.getCharMap(), w0 = getSizeInCellsX(), x20 = this,
// w24/w21/w22/w23 = min_i/min_j/max_i/max_j). Branchless: each cell is
//   m = (c == 255) ? old : ((old == 255 || c > old) ? c : old)
// with ccmp/csel, stored unconditionally (the same bytes where nothing changes). costmap_ is loaded once
// (the original reloads it per cell, since the master store may alias it): precondition, the costmap_
// field [this + 272, +8) is outside [master, master + 2^32).
    .text
    .globl updateWithMax_region
    .p2align 2
updateWithMax_region:
    // two words of padding, run once per call, so the row loop falls through to 0xedb74
    nop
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
    ldrb w7, [x19, w1, uxtw]
    cmp w7, #255
    ccmp w10, w7, #2, ne
    csel w11, w10, w7, hi
    cmp w10, #255
    csel w11, w7, w11, eq
    strb w11, [x19, w1, uxtw]
    add w1, w1, #1
    cmp w9, w1
    b.ne .Lm_cell
.Lm_next:
    add w21, w21, #1
    add w9, w9, w0
    cmp w23, w21
    b.ne .Lm_row
.Lm_exit:  // = 0xedb74, the original's epilogue (the region is [0xedb10, 0xedb74))
