@ Schedule the radix-4 butterfly in the original fixed16 kf_work.
.syntax unified
.thumb
.text
    mov.w r12, #32768
    str.w r9, [sp, #96]
    mul r8, r5, r2
    ldrsh r9, [r9, #-2]
    mls r3, r0, r1, r8
    ldrsh.w r8, [r4, #264]
    str.w r8, [sp, #72]
    ldrsh.w r10, [r4, #266]
    ldr r6, [sp, #64]
    muls r0, r2, r0
    ldrh r2, [r7, #-2]
