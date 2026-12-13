// arm_nn_mat_mult_nt_t_s8, 16-column inner loop [0x272a0, 0x27320): two lhs rows x two rhs rows.
// The original widens each 8h product vector with saddw/saddw2 into 16 accumulators (4 per
// row pair); the epilogue adds each group of 4 and reduces across lanes. Here each product is
// folded pairwise (sadalp) into the group's one accumulator the preheader seeds (v22..v25); the
// other 12 keep their start values, so the unchanged epilogue sums the same total.
    .text
.Lloop:                    // 0x272a0
    ldr q26, [x6]
    ldr q27, [x0]
    subs x22, x22, #16
    ldr q28, [x6, x16]
    ldr q31, [x0, x18]
    add x6, x6, #16
    add x0, x0, #16
    smull v29.8h, v27.8b, v26.8b
    smull2 v30.8h, v27.16b, v26.16b
    smull v8.8h, v27.8b, v28.8b
    smull2 v27.8h, v27.16b, v28.16b
    smull v9.8h, v31.8b, v26.8b
    smull2 v26.8h, v31.16b, v26.16b
    smull v10.8h, v31.8b, v28.8b
    smull2 v28.8h, v31.16b, v28.16b
    sadalp v22.4s, v29.8h
    sadalp v22.4s, v30.8h
    sadalp v23.4s, v8.8h
    sadalp v23.4s, v27.8h
    sadalp v24.4s, v9.8h
    sadalp v24.4s, v26.8h
    sadalp v25.4s, v10.8h
    sadalp v25.4s, v28.8h
    b.ne .Lloop
    b .Lout
    .rept 7
    nop
    .endr
.Lout:                          // 0x27320
