.text
// Minor-axis correction in the z-major clearVoxelLineInMap loop.
    cmp w10, w0
    csel w6, w15, wzr, ls
    add w17, w17, w6
    csel w6, w10, wzr, ls
    sub w23, w0, w6
