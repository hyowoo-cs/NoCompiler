@ Inline the scale calculation following MaxAbs16.
.syntax unified
.thumb
.text
    clz r0, r0
    subs r0, #17
    cmp r0, #15
    it hs
    movhs r0, #0
    cmp r6, #1
