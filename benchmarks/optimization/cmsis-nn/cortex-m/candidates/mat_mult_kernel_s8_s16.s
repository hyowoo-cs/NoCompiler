    .syntax unified
    .thumb
    .text
    .thumb_func
    .globl mat_mult_kernel_s8_s16
@ arm_nn_mat_mult_kernel_s8_s16 (clang -O3, Cortex-M7) with the byte rotations folded into
@ sxtb16 (ror #8): the 2x2 SMLAD loop 24 -> 22 instructions per iteration, the 1x2 loop 13 -> 12;
@ the 2x2 loop scheduled so that independent loads and ALU ops fill the SMLAD gaps (llvm-mca
@ Cortex-M7: 17 -> 15 cycles per iteration).
@ Everything else as the original (reassembled from it byte for byte).
mat_mult_kernel_s8_s16:
    push.w {r4, r5, r6, r7, r8, r9, r10, r11, lr}  @ 8010538
    sub sp, #52  @ 801053c
    str r3, [sp, #48]  @ 801053e
    mov r5, r0  @ 8010540
    ldrd r6, r3, [sp, #112]  @ 8010542
    ldrd r11, r7, [sp, #104]  @ 8010546
    lsrs r4, r2, #1  @ 801054a
    add.w r10, r3, r2  @ 801054c
    ldr r0, [sp, #88]  @ 8010550
    str r2, [sp]  @ 8010552
    strd r0, r3, [sp, #40]  @ 8010554
    str r1, [sp, #20]  @ 8010558
    beq.w .L8010850  @ 801055a
    add.w r0, r1, r7, lsl #1  @ 801055e
    str r0, [sp, #8]  @ 8010562
    asr.w r1, r11, #31  @ 8010564
    lsl.w r9, r7, #1  @ 8010568
    add.w r1, r11, r1, lsr #30  @ 801056c
    asrs r0, r1, #2  @ 8010570
    str r0, [sp, #4]  @ 8010572
    add.w r0, r11, #3  @ 8010574
    str r0, [sp, #16]  @ 8010578
    and r0, r11, #3  @ 801057a
    str r0, [sp, #12]  @ 801057e
    mov r0, r5  @ 8010580
    b .L8010724  @ 8010582
    nop  @ 8010584
    nop  @ 8010586
.L8010588:
    add r0, r7  @ 8010588
.L801058a:
    str r0, [sp, #24]  @ 801058a
    ldr r0, [sp, #48]  @ 801058c
    ldr.w r11, [sp, #40]  @ 801058e
    movs r6, #0  @ 8010592
    ldr r1, [r0]  @ 8010594
    mov.w r0, #4294967295  @ 8010596
    ldr.w r7, [r11]  @ 801059a
    ldr.w r12, [sp, #92]  @ 801059e
    bic.w r3, r1, r1, asr #31  @ 80105a2
    ldr r4, [sp, #96]  @ 80105a6
    lsls r2, r3  @ 80105a8
    mov.w r3, #1073741824  @ 80105aa
    smlal r3, r6, r2, r7  @ 80105ae
    and.w r1, r1, r1, asr #31  @ 80105b2
    rsbs r1, r1, #0  @ 80105b6
    ldr r5, [sp, #100]  @ 80105b8
    lsrs r2, r3, #31  @ 80105ba
    lsl.w r3, r0, r1  @ 80105bc
    orr.w r2, r2, r6, lsl #1  @ 80105c0
    mvns r7, r3  @ 80105c4
    asr.w r1, r2, r1  @ 80105c6
    bics r2, r3  @ 80105ca
    ubfx r6, r6, #30, #1  @ 80105cc
    add r1, r12  @ 80105d0
    add.w r3, r6, r7, lsr #1  @ 80105d2
    mov.w r7, #1073741824  @ 80105d6
    cmp r2, r3  @ 80105da
    mov.w r6, #0  @ 80105dc
    it hi  @ 80105e0
    addhi r1, #1  @ 80105e2
    cmp r1, r4  @ 80105e4
    it le  @ 80105e6
    movle r1, r4  @ 80105e8
    cmp r1, r5  @ 80105ea
    it ge  @ 80105ec
    movge r1, r5  @ 80105ee
    ldr r0, [sp, #44]  @ 80105f0
    ldr.w r12, [sp, #48]  @ 80105f2
    strb r1, [r0], #2  @ 80105f6
    ldr.w r1, [r12]  @ 80105fa
    ldr.w r3, [r11]  @ 80105fe
    bic.w r2, r1, r1, asr #31  @ 8010602
    lsl.w r2, r10, r2  @ 8010606
    and.w r1, r1, r1, asr #31  @ 801060a
    smlal r7, r6, r2, r3  @ 801060e
    rsbs r1, r1, #0  @ 8010612
    mov.w r3, #4294967295  @ 8010614
    lsls r3, r1  @ 8010618
    lsrs r2, r7, #31  @ 801061a
    mvns r7, r3  @ 801061c
    orr.w r2, r2, r6, lsl #1  @ 801061e
    ubfx r6, r6, #30, #1  @ 8010622
    asr.w r1, r2, r1  @ 8010626
    bics r2, r3  @ 801062a
    add.w r3, r6, r7, lsr #1  @ 801062c
    ldr r6, [sp, #92]  @ 8010630
    add r1, r6  @ 8010632
    cmp r2, r3  @ 8010634
    it hi  @ 8010636
    addhi r1, #1  @ 8010638
    mov.w r7, #1073741824  @ 801063a
    movs r6, #0  @ 801063e
    cmp r1, r4  @ 8010640
    it le  @ 8010642
    movle r1, r4  @ 8010644
    cmp r1, r5  @ 8010646
    it ge  @ 8010648
    movge r1, r5  @ 801064a
    ldr.w r10, [sp, #36]  @ 801064c
    strb r1, [r10], #2  @ 8010650
    ldr.w r1, [r12, #4]  @ 8010654
    ldr.w r3, [r11, #4]  @ 8010658
    bic.w r2, r1, r1, asr #31  @ 801065c
    lsl.w r2, r8, r2  @ 8010660
    ldr.w r8, [sp, #92]  @ 8010664
    smlal r7, r6, r2, r3  @ 8010668
    and.w r1, r1, r1, asr #31  @ 801066c
    rsbs r1, r1, #0  @ 8010670
    mov.w r3, #4294967295  @ 8010672
    lsrs r2, r7, #31  @ 8010676
    lsls r3, r1  @ 8010678
    orr.w r2, r2, r6, lsl #1  @ 801067a
    mvns r7, r3  @ 801067e
    asr.w r1, r2, r1  @ 8010680
    bics r2, r3  @ 8010684
    ubfx r6, r6, #30, #1  @ 8010686
    add r1, r8  @ 801068a
    add.w r3, r6, r7, lsr #1  @ 801068c
    mov.w r7, #1073741824  @ 8010690
    cmp r2, r3  @ 8010694
    mov.w r6, #0  @ 8010696
    it hi  @ 801069a
    addhi r1, #1  @ 801069c
    cmp r1, r4  @ 801069e
    it le  @ 80106a0
    movle r1, r4  @ 80106a2
    cmp r1, r5  @ 80106a4
    it ge  @ 80106a6
    movge r1, r5  @ 80106a8
    str r0, [sp, #44]  @ 80106aa
    strb r1, [r0, #-1]  @ 80106ac
    mov.w r0, #4294967295  @ 80106b0
    ldr.w r1, [r12, #4]  @ 80106b4
    ldr.w r3, [r11, #4]  @ 80106b8
    add.w r11, r11, #8  @ 80106bc
    add.w r12, r12, #8  @ 80106c0
    bic.w r2, r1, r1, asr #31  @ 80106c4
    lsl.w r2, lr, r2  @ 80106c8
    smlal r7, r6, r2, r3  @ 80106cc
    and.w r1, r1, r1, asr #31  @ 80106d0
    rsbs r1, r1, #0  @ 80106d4
    lsrs r2, r7, #31  @ 80106d6
    lsl.w r3, r0, r1  @ 80106d8
    orr.w r2, r2, r6, lsl #1  @ 80106dc
    mvns r7, r3  @ 80106e0
    asr.w r1, r2, r1  @ 80106e2
    bics r2, r3  @ 80106e6
    ubfx r6, r6, #30, #1  @ 80106e8
    add r1, r8  @ 80106ec
    add.w r3, r6, r7, lsr #1  @ 80106ee
    cmp r2, r3  @ 80106f2
    it hi  @ 80106f4
    addhi r1, #1  @ 80106f6
    cmp r1, r4  @ 80106f8
    it le  @ 80106fa
    movle r1, r4  @ 80106fc
    cmp r1, r5  @ 80106fe
    it ge  @ 8010700
    movge r1, r5  @ 8010702
    ldr r4, [sp, #28]  @ 8010704
    str.w r11, [sp, #40]  @ 8010706
    subs r4, #1  @ 801070a
    ldr.w r11, [sp, #104]  @ 801070c
    ldr r0, [sp, #24]  @ 8010710
    strb r1, [r10, #-1]  @ 8010712
    lsls r1, r4, #16  @ 8010716
    add r0, r11  @ 8010718
    ldr r6, [sp, #32]  @ 801071a
    str.w r12, [sp, #48]  @ 801071c
    beq.w .L8010852  @ 8010720
.L8010724:
    str.w r10, [sp, #36]  @ 8010724
    cbz r6, .L8010750  @ 8010728
    ldrd r10, lr, [r6], #8  @ 801072a
    ldr r1, [sp, #16]  @ 801072e
    cmp r1, #7  @ 8010730
    strd r4, r6, [sp, #28]  @ 8010732
    bhs .L8010764  @ 8010736
.L8010738:
    add.w r12, r0, r11  @ 8010738
    ldr.w r11, [sp, #8]  @ 801073c
    ldr r1, [sp, #20]  @ 8010740
    mov r8, lr  @ 8010742
    mov r2, r10  @ 8010744
    ldr r7, [sp, #12]  @ 8010746
    cmp r7, #0  @ 8010748
    bne .L80107e0  @ 801074a
    b .L801058a  @ 801074c
    nop  @ 801074e
.L8010750:
    mov.w lr, #0  @ 8010750
    mov.w r10, #0  @ 8010754
    movs r6, #0  @ 8010758
    ldr r1, [sp, #16]  @ 801075a
    cmp r1, #7  @ 801075c
    strd r4, r6, [sp, #28]  @ 801075e
    blo .L8010738  @ 8010762
.L8010764:
    subs r0, #4  @ 8010764
    mov r2, r10  @ 8010766
    mov r8, lr  @ 8010768
    ldr.w r12, [sp, #4]  @ 801076a
    ldr r1, [sp, #20]  @ 801076e
.L8010770:
    add.w r5, r0, r11  @ 8010770
    ldr r7, [r1]
    ldr.w r11, [r1, r9]
    ldr r3, [r0, #4]!
    ldr r5, [r5, #4]
    sxtb16 r4, r3
    sxtb16 r6, r5
    smlad r2, r4, r7, r2
    sxtb16 r3, r3, ror #8
    smlad r4, r4, r11, r10
    subs.w r12, r12, #1
    smlad r8, r6, r7, r8
    ldr r7, [r1, #4]
    smlad lr, r6, r11, lr
    add.w r6, r1, r9
    ldr.w r11, [sp, #104]
    add.w r1, r1, #8
    ldr r6, [r6, #4]
    smlad r2, r3, r7, r2
    smlad r10, r3, r6, r4
    sxtb16 r3, r5, ror #8
    smlad r8, r3, r7, r8
    smlad lr, r3, r6, lr
    bne .L8010770  @ 80107cc
    adds r0, #4  @ 80107ce
    add.w r12, r0, r11  @ 80107d0
    add.w r11, r1, r9  @ 80107d4
    ldr r7, [sp, #12]  @ 80107d8
    cmp r7, #0  @ 80107da
    beq.w .L801058a  @ 80107dc
.L80107e0:
    ldrsb.w r3, [r0]  @ 80107e0
    ldrsh.w r6, [r1]  @ 80107e4
    ldrsh.w r4, [r11]  @ 80107e8
    ldrsb.w r5, [r12]  @ 80107ec
    smlabb r2, r6, r3, r2  @ 80107f0
    cmp r7, #1  @ 80107f4
    smlabb r10, r4, r3, r10  @ 80107f6
    smlabb r8, r5, r6, r8  @ 80107fa
    smlabb lr, r4, r5, lr  @ 80107fe
    beq.w .L8010588  @ 8010802
    ldrsb.w r3, [r0, #1]  @ 8010806
    ldrsh.w r4, [r1, #2]  @ 801080a
    ldrsh.w r5, [r11, #2]  @ 801080e
    ldrsb.w r6, [r12, #1]  @ 8010812
    smlabb r2, r4, r3, r2  @ 8010816
    cmp r7, #2  @ 801081a
    smlabb r10, r5, r3, r10  @ 801081c
    smlabb r8, r6, r4, r8  @ 8010820
    smlabb lr, r5, r6, lr  @ 8010824
    beq.w .L8010588  @ 8010828
    ldrsb.w r3, [r0, #2]  @ 801082c
    ldrsh.w r1, [r1, #4]  @ 8010830
    ldrsh.w r4, [r11, #4]  @ 8010834
    ldrsb.w r6, [r12, #2]  @ 8010838
    smlabb r2, r1, r3, r2  @ 801083c
    smlabb r10, r4, r3, r10  @ 8010840
    smlabb r8, r6, r1, r8  @ 8010844
    smlabb lr, r4, r6, lr  @ 8010848
    b .L8010588  @ 801084c
    nop  @ 801084e
.L8010850:
    mov r0, r5  @ 8010850
.L8010852:
    ldr.w r8, [sp]  @ 8010852
    lsls.w r1, r8, #31  @ 8010856
    bne .L8010870  @ 801085a
    ldr.w lr, [sp, #44]  @ 801085c
    add.w r0, lr, r8  @ 8010860
    add sp, #52  @ 8010864
    pop.w {r4, r5, r6, r7, r8, r9, r10, r11, pc}  @ 8010866
    nop  @ 801086a
    nop  @ 801086c
    nop  @ 801086e
.L8010870:
    cbz r6, .L80108d0  @ 8010870
    ldr.w lr, [r6]  @ 8010872
    asr.w r1, r11, #2  @ 8010876
    ldr r7, [sp, #20]  @ 801087a
    cbz r1, .L80108de  @ 801087c
.L801087e:
    ldr r2, [sp, #108]  @ 801087e
    subs r0, #4  @ 8010880
    lsl.w r9, r2, #1  @ 8010882
    mov r12, lr  @ 8010886
.L8010888:
    add.w r3, r7, r9  @ 8010888
    ldr r5, [r0, #4]!  @ 801088c
    ldr r6, [r7]  @ 8010890
    ldr.w r4, [r7, r9]  @ 8010892
    sxtb16 r2, r5, ror #8  @ 8010896
    sxtb16 r5, r5  @ 801089a
    smlad r6, r5, r6, lr  @ 801089e
    smlad r5, r5, r4, r12  @ 80108a2
    ldr r4, [r7, #4]  @ 80108a6
    adds r7, #8  @ 80108a8
    subs r1, #1  @ 80108aa
    ldr r3, [r3, #4]  @ 80108b0
    smlad lr, r2, r4, r6  @ 80108b2
    smlad r12, r2, r3, r5  @ 80108b6
    bne .L8010888  @ 80108ba
    adds r2, r0, #4  @ 80108bc
    ldr r0, [sp, #108]  @ 80108be
    add.w r1, r7, r0, lsl #1  @ 80108c0
    ands r0, r11, #3  @ 80108c4
    bne .L80108ee  @ 80108c8
    b .L8010934  @ 80108ca
    nop  @ 80108cc
    nop  @ 80108ce
.L80108d0:
    mov.w lr, #0  @ 80108d0
    asr.w r1, r11, #2  @ 80108d4
    ldr r7, [sp, #20]  @ 80108d8
    cmp r1, #0  @ 80108da
    bne .L801087e  @ 80108dc
.L80108de:
    mov r2, r0  @ 80108de
    ldr r0, [sp, #108]  @ 80108e0
    mov r12, lr  @ 80108e2
    add.w r1, r7, r0, lsl #1  @ 80108e4
    ands r0, r11, #3  @ 80108e8
    beq .L8010934  @ 80108ec
.L80108ee:
    mov r5, r2  @ 80108ee
    ldrsb.w r2, [r2]  @ 80108f0
    ldrsh.w r3, [r7]  @ 80108f4
    ldrsh.w r4, [r1]  @ 80108f8
    cmp r0, #1  @ 80108fc
    smlabb lr, r3, r2, lr  @ 80108fe
    smlabb r12, r4, r2, r12  @ 8010902
    beq .L8010934  @ 8010906
    ldrsb.w r2, [r5, #1]  @ 8010908
    ldrsh.w r3, [r7, #2]  @ 801090c
    ldrsh.w r4, [r1, #2]  @ 8010910
    cmp r0, #2  @ 8010914
    smlabb lr, r3, r2, lr  @ 8010916
    smlabb r12, r4, r2, r12  @ 801091a
    beq .L8010934  @ 801091e
    ldrsb.w r0, [r5, #2]  @ 8010920
    ldrsh.w r2, [r7, #4]  @ 8010924
    ldrsh.w r1, [r1, #4]  @ 8010928
    smlabb lr, r2, r0, lr  @ 801092c
    smlabb r12, r1, r0, r12  @ 8010930
.L8010934:
    ldr.w r9, [sp, #48]  @ 8010934
    movs r3, #0  @ 8010938
    ldr.w r11, [sp, #40]  @ 801093a
    mov.w r7, #1073741824  @ 801093e
    ldr.w r0, [r9]  @ 8010942
    ldr r4, [sp, #96]  @ 8010946
    ldr.w r2, [r11]  @ 8010948
    ldr r5, [sp, #100]  @ 801094c
    bic.w r1, r0, r0, asr #31  @ 801094e
    lsl.w r1, lr, r1  @ 8010952
    ldr.w lr, [sp, #92]  @ 8010956
    smlal r7, r3, r1, r2  @ 801095a
    and.w r0, r0, r0, asr #31  @ 801095e
    rsbs r2, r0, #0  @ 8010962
    mov.w r0, #4294967295  @ 8010964
    lsrs r1, r7, #31  @ 8010968
    lsl.w r7, r0, r2  @ 801096a
    mvns r6, r7  @ 801096e
    orr.w r1, r1, r3, lsl #1  @ 8010970
    ubfx r3, r3, #30, #1  @ 8010974
    asr.w r2, r1, r2  @ 8010978
    bics r1, r7  @ 801097c
    add.w r3, r3, r6, lsr #1  @ 801097e
    mov.w r7, #1073741824  @ 8010982
    cmp r1, r3  @ 8010986
    add.w r1, r2, lr  @ 8010988
    it hi  @ 801098c
    addhi r1, #1  @ 801098e
    movs r3, #0  @ 8010990
    cmp r1, r4  @ 8010992
    it le  @ 8010994
    movle r1, r4  @ 8010996
    cmp r1, r5  @ 8010998
    it ge  @ 801099a
    movge r1, r5  @ 801099c
    ldr.w lr, [sp, #44]  @ 801099e
    strb r1, [lr], #1  @ 80109a2
    ldr.w r1, [r9]  @ 80109a6
    ldr.w r6, [r11]  @ 80109aa
    bic.w r2, r1, r1, asr #31  @ 80109ae
    lsl.w r2, r12, r2  @ 80109b2
    and.w r1, r1, r1, asr #31  @ 80109b6
    smlal r7, r3, r2, r6  @ 80109ba
    rsbs r1, r1, #0  @ 80109be
    lsls r0, r1  @ 80109c0
    lsrs r2, r7, #31  @ 80109c2
    mvns r7, r0  @ 80109c4
    orr.w r2, r2, r3, lsl #1  @ 80109c6
    ubfx r3, r3, #30, #1  @ 80109ca
    bic.w r0, r2, r0  @ 80109ce
    asr.w r1, r2, r1  @ 80109d2
    add.w r2, r3, r7, lsr #1  @ 80109d6
    cmp r0, r2  @ 80109da
    ldr r0, [sp, #92]  @ 80109dc
    add r0, r1  @ 80109de
    it hi  @ 80109e0
    addhi r0, #1  @ 80109e2
    cmp r0, r4  @ 80109e4
    it le  @ 80109e6
    movle r0, r4  @ 80109e8
    cmp r0, r5  @ 80109ea
    it ge  @ 80109ec
    movge r0, r5  @ 80109ee
    strb.w r0, [r10]  @ 80109f0
    add.w r0, lr, r8  @ 80109f4
    add sp, #52  @ 80109f8
    pop.w {r4, r5, r6, r7, r8, r9, r10, r11, pc}  @ 80109fa
