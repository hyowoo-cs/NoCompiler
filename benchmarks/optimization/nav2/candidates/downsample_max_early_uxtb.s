.text
// Put the returned byte's mask before the comparison, off the accumulator dependency.
    uxtb w3, w0
    cmp w20, w3
    csel w20, w3, w20, hi
