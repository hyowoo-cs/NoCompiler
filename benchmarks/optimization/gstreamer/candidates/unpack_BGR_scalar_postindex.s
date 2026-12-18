.text
    add x8, x13, #3
.Lpixel:
    sturb w11, [x8, #-3]
    subs x9, x9, #1
    ldrb w12, [x10, #2]
    sturb w12, [x8, #-2]
    ldrb w12, [x10, #1]
    sturb w12, [x8, #-1]
    ldrb w12, [x10], #3
    strb w12, [x8], #4
    b.ne .Lpixel
    b .Lexit
    .org 0x30
.Lexit:
