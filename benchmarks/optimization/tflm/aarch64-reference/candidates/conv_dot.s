.text
    ldr q29, [x15, x1]
    ldr q30, [x17, x1]
    add x1, x1, #16
    ldr x0, [sp, #160]
    saddlp v26.8h, v30.16b
    .inst 0x4e9e97bf  // sdot v31.4s, v29.16b, v30.16b
    saddlp v26.4s, v26.8h
    mla v31.4s, v28.4s, v26.4s
    cmp x0, x1
    b .Lloop_test
.org 84
.Lloop_test:
