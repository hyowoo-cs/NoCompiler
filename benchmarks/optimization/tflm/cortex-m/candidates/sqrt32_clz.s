@ Replace Sqrt32's nonzero-input call to MostSignificantBit32 and the subtraction.
.syntax unified
.thumb
.text
    clz r0, r0
    nop.w
