// The checked December package has .text VA == file offset. Keep both BLs
// and all 224 function bytes intact. At the two original PLT locations
// branch to the package's leaf accessors, without loading ROS dependencies.
.text
.macro merge name,file
.balign 4096
.Lbase\name:
    b .Lmap\name
.org .Lbase\name + (0x664a0 - 0x65a00)
    b .Lwidth\name
.org .Lbase\name + (0x6bff0 - 0x65a00)
.Lmap\name:
    .incbin "\file", 0x6bff0, 28
.org .Lbase\name + (0x6c540 - 0x65a00)
.Lwidth\name:
    .incbin "\file", 0x6c540, 28
.org .Lbase\name + (0xedab0 - 0x65a00)
.globl \name
.type \name,%function
\name:
    .incbin "\file", 0xedab0, 224
.size \name, .-\name
.endm
merge original,orig.so
merge patched,new.so
.section .note.GNU-stack,"",%progbits
