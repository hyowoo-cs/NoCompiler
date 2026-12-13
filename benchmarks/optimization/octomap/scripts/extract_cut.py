#!/usr/bin/env python3
"""Re-assemblable .s for a function range of an ELF with cold sub-ranges cut out.
usage: extract_cut.py LIB START SIZE NAME CUT_START:CUT_END=MARKER:RESUME [...] > out.s
Each cut range [CUT_START, CUT_END) (an error path calling into libstdc++, an EH landing pad) is dropped;
branches into it go to a block `mov w0, #MARKER; b RESUME` (RESUME: an address inside the function, e.g. the
epilogue). The checker rejects jumps out of the compared function, so the cold path is modelled as a
distinct return value: the theorem then says both sides enter it under the same conditions (see README,
'cut paths'). MARKER=- drops the range without a block (unreachable code such as a landing pad)."""
import re, subprocess, sys
lib, start, size, name = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0), sys.argv[4]
cuts = []
for c in sys.argv[5:]:
    r, m = c.split("=")
    a, b = (int(x, 0) for x in r.split(":"))
    if m == "-": cuts.append((a, b, None, None)); continue
    marker, resume = m.split(":")
    cuts.append((a, b, f".L{name}_cut{a:x}", (int(marker), int(resume, 0))))
def cut_of(a):
    for lo, hi, stub, _ in cuts:
        if lo <= a < hi: return stub or "-"
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
                      f"--stop-address={start+size}", lib], capture_output=True, text=True).stdout
ins = []
for l in dis.splitlines():
    m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*([^<]*)", l)
    if m: ins.append((int(m.group(1), 16), m.group(2), m.group(3).strip()))
targets, out = set(), []
for a, op, ops in ins:
    if cut_of(a): continue
    if op in ("b", "bl", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b."):
        t = int(ops.split(",")[-1].strip(), 16)
        stub = cut_of(t)
        if stub == "-": sys.exit(f"branch into a dropped range at {a:#x}")
        if stub: lab = stub
        elif start <= t < start + size: targets.add(t); lab = f".L{name}_{t-start:x}"
        else: sys.exit(f"branch out of range at {a:#x}")
        ops = ",".join(ops.split(",")[:-1] + [f" {lab}"]).lstrip(",").strip()
    elif op in ("adr", "adrp"): sys.exit(f"pc-relative at {a:#x} outside the cuts")
    out.append((a, op, ops))
for lo, hi, stub, mr in cuts:
    if mr: targets.add(mr[1])
print(f"    .text\n    .globl {name}\n    .p2align 2\n    .type {name},%function\n{name}:")
for a, op, ops in out:
    if a in targets: print(f".L{name}_{a-start:x}:")
    print(f"    {op} {ops}")
for lo, hi, stub, mr in cuts:
    if mr: print(f"{stub}:\n    mov w0, #{mr[0]}\n    b .L{name}_{mr[1]-start:x}")
print(f"    .size {name}, .-{name}")
