// libvoxel_grid.so: getVoxelColumn's two bitsBelowThreshold calls, [0x31dc,0x322c).
.text
    cbz w1, .Lunknown
    cbz w4, .Lmarked
    fmov s0, w1
    cnt v0.8b, v0.8b
    addv b0, v0.8b
    fmov w1, s0
    cmp w1, w4
    b.hi .Lmarked
.Lunknown:
    cbz w0, .Ldone
    cbz w3, .Lunknown_nonempty
    fmov s0, w0
    cnt v0.8b, v0.8b
    addv b0, v0.8b
    fmov w0, s0
    cmp w0, w3
    cset w0, hi
    b .Ldone
.Lunknown_nonempty:
    mov w0, #1
    b .Ldone
.Lmarked:
    b .+0x94 // 0x3228 → the original MARKED return path at 0x32bc.
.Ldone:
