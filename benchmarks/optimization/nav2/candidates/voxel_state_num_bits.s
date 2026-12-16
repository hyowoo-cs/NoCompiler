// libvoxel_grid.so: getVoxel's inlined numBits and state classification, [0x2fe0,0x3000).
.text
    cbz w0, .Ldone
    sub w1, w0, #1
    tst w0, w1
    cset w0, ne
    add w0, w0, #1
    b .Ldone
.org 32
.Ldone:
