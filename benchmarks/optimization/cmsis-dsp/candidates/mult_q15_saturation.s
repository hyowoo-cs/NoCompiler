.syntax unified
.thumb
.text
    ssat r1, #16, r5, asr #15
    ssat r5, #16, r7
    ssat r6, #16, r6, asr #15
    ssat r0, #16, r0, asr #15
    b.n .Lpack
.org 22
.Lpack:
