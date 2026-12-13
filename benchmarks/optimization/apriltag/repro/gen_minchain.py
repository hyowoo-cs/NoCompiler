#!/usr/bin/env python3
"""B7 reproducer: min of N+1 bytes by a cmp/csel chain (as clang emits for AprilTag's tile min).
Each step mentions the running minimum twice, so its term tree has 2^N nodes.
Usage: gen_minchain.py N > minchainN.s  (minL: bytes 0..N in order; minR: the same chain from byte N down)."""
import sys
n = int(sys.argv[1])
for f in ("minL", "minR"):
    print(f"    .globl {f}\n    .p2align 2\n    .type {f},%function\n{f}:")
    order = list(range(n + 1)) if f == "minL" else list(range(n, -1, -1))
    print(f"    ldrb w8, [x0, #{order[0]}]")
    for i in order[1:]:
        print(f"    ldrb w9, [x0, #{i}]")
        print("    cmp w9, w8")
        print("    csel w8, w9, w8, lo")
    print("    mov w0, w8\n    ret")
