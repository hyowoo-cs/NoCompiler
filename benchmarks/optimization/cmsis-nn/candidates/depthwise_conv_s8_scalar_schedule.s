.text
    ldr w0, [sp, #376]
    ldr w11, [sp, #352]
    add w0, w0, #1
    cmp w0, w11
    ldr w13, [sp, #360]
    ldr w11, [sp, #344]
    add w13, w13, w11
    add w28, w28, w11
    sub w27, w27, w11
