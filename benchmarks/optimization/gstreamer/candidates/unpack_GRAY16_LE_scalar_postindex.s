.text
    add x10, x11, #4
    mov w11, #65535
.Lpixel:
    sturh w11, [x10, #-4]
    subs x8, x8, #1
    ldrh w13, [x9], #2
    sturh w13, [x10, #-2]
    str w12, [x10], #8
    b.ne .Lpixel
    b .Lexit
    .org 0x28
.Lexit:
