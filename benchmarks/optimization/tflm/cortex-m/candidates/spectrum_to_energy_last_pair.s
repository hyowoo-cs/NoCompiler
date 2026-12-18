@ Final complex square sum in SpectrumToEnergy's four-bin loop.
.syntax unified
.thumb
.text
    ldr.w r1, [r5, #28]
    strd lr, r0, [r11, #12]
    add.w r2, r2, #16
    add.w r4, r4, #16
    add.w r6, r6, #16
    smuad r0, r1, r1
    b .Lend
.org 32
.Lend:
