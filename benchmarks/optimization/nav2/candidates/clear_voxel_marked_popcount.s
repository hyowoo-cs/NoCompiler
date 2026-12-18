.text
// Replace the first threshold check in the z-major ClearVoxelInMap action.
.Lstart:
    cbz w8, .Lstart + 0x2c
    cbz w3, .Lstart + 0x60
    fmov s0, w8
    cnt v0.8b, v0.8b
    addv b0, v0.8b
    fmov w0, s0
    cmp w3, w0
    b.lo .Lstart + 0x60
    b .Lstart + 0x2c
    .org 0x2c
