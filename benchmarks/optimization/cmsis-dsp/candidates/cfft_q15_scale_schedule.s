.syntax unified
.thumb
.text
    ldrh	r4, [r2, #-24]
    ldrh	r7, [r2, #-30]
    lsls	r7, r7, #1
    ldrh	r6, [r2, #-28]
    ldrh	r5, [r2, #-26]
    strh	r7, [r2, #-30]
    lsls	r6, r6, #1
    lsls	r5, r5, #1
    lsls	r7, r4, #1
    strh	r6, [r2, #-28]
    strh	r5, [r2, #-26]
    ldrh	r6, [r2, #-22]
    strh	r7, [r2, #-24]
    ldrh	r5, [r2, #-18]
    ldrh	r7, [r2, #-20]
    ldrh	r4, [r2, #-16]
    lsls	r6, r6, #1
    strh	r6, [r2, #-22]
    lsls	r7, r7, #1
    lsls	r5, r5, #1
    lsls	r6, r4, #1
    strh	r7, [r2, #-20]
    strh	r5, [r2, #-18]
    ldrh	r7, [r2, #-14]
    strh	r6, [r2, #-16]
    ldrh	r6, [r2, #-12]
    ldrh	r4, [r2, #-8]
    ldrh	r5, [r2, #-10]
    lsls	r7, r7, #1
    strh	r7, [r2, #-14]
    lsls	r6, r6, #1
    lsls	r5, r5, #1
    lsls	r7, r4, #1
    strh	r6, [r2, #-12]
    subs	r1, #4
    strh	r5, [r2, #-10]
    ldrh	r6, [r2, #-6]
    lsls	r6, r6, #1
    cmp	r3, r1
    strh	r7, [r2, #-8]
    ldrh	r4, [r2]
    ldrh	r5, [r2, #-2]
    ldrh	r7, [r2, #-4]
    strh	r6, [r2, #-6]
    lsl.w	r6, r4, #1
    lsl.w	r7, r7, #1
    strh	r7, [r2, #-4]
    lsl.w	r5, r5, #1
    strh	r5, [r2, #-2]
    strh	r6, [r2], #32
