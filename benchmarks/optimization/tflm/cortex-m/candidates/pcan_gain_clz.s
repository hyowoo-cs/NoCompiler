.syntax unified
.thumb
.text
    clz r0, r7
    rsb.w r0, r0, #32
    lsls r1, r0, #16
    mov r5, r9
    b.n .Lcontinue
.org 18
.Lcontinue:
