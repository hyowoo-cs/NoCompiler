#!/usr/bin/env python3
"""Re-assemblable .s for a function of an ELF (benchmarks/optimization/octomap/scripts/extract.py, plus calls
through the PLT: `bl <SYM@plt>` becomes `bl SYM`, for the harness to define).
usage: extract.py LIB START SIZE NAME > out.s"""
import re, subprocess, sys
lib, start, size, name = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0), sys.argv[4]
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
                      f"--stop-address={start+size}", lib], capture_output=True, text=True).stdout
ins = []
for l in dis.splitlines():
    m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*([^<]*)(<([^>]*)>)?", l)
    if m: ins.append((int(m.group(1), 16), m.group(2), m.group(3).strip(), m.group(5)))
targets, out = set(), []
for a, op, ops, sym in ins:
    if op in ("b", "bl", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b."):
        t = int(ops.split(",")[-1].strip(), 16)
        if start <= t < start + size:
            targets.add(t); ops = ",".join(ops.split(",")[:-1] + [f" .L{name}_{t-start:x}"]).lstrip(",").strip()
        elif op == "bl" and sym and sym.endswith("@plt"):
            ops = sym[:-4]
        else:
            sys.exit(f"branch out of range at {a:#x}")
    elif op in ("adr", "adrp") or "ldr" in op and "#0x" in ops and "[" not in ops: sys.exit(f"pc-relative data at {a:#x}")
    out.append((a, op, ops))
print(f"    .text\n    .globl {name}\n    .p2align 2\n    .type {name},%function\n{name}:")
for a, op, ops in out:
    if a in targets: print(f".L{name}_{a-start:x}:")
    print(f"    {op} {ops}")
print(f"    .size {name}, .-{name}")
