.text
    add x9, x13, #1
    add x10, x10, #2
.Lpixel:
    ldrb w11, [x9, #2]
    subs x8, x8, #1
    sturb w11, [x10, #-2]
    ldrb w11, [x9, #1]
    sturb w11, [x10, #-1]
    ldrb w11, [x9], #4
    strb w11, [x10], #3
    b.ne .Lpixel
    nop
