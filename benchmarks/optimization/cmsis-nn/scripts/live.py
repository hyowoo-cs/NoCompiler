#!/usr/bin/env python3
"""GPR liveness at given addresses of a leaf AArch64 function (llvm-objdump text), for choosing a region's
`outs`: the general registers that some path from the address reads before writing.
usage: live.py LIB START SIZE ADDR..."""
import re, subprocess, sys
lib, start, size = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0)
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
                      f"--stop-address={start + size}", lib], capture_output=True, text=True).stdout
ins = {}
order = []
for l in dis.splitlines():
    m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*([^<]*)", l)
    if m:
        a = int(m.group(1), 16); ins[a] = (m.group(2), m.group(3).strip()); order.append(a)
R = re.compile(r"\b([wx])(\d+|zr)\b|\bsp\b")
def regs(s):
    return [int(n) for n in re.findall(r"\b[wx](\d+)\b", s)] + ([31] if re.search(r"\bsp\b", s) else [])
NODEF = ("str", "stp", "stur", "strb", "strh", "sturb", "sturh", "cmp", "cmn", "tst", "ccmp", "ccmn",
         "cbz", "cbnz", "tbz", "tbnz", "b", "ret", "br", "prfm")
def du(a):
    op, ops = ins[a]
    parts = [p.strip() for p in re.split(r",(?![^\[]*\])", ops)] if ops else []
    d, u = set(), set()
    if op == "ret": return set(), {0} | set(range(19, 32))  # AAPCS64: result + callee-saved
    base = op.split(".")[0]
    if base in NODEF or op.startswith("b."):
        for p in parts: u |= set(regs(p))
    elif op.startswith("ld") and op.startswith("ldp") or op.startswith("ldnp"):
        d |= set(regs(parts[0])) | set(regs(parts[1])); u |= set(regs(",".join(parts[2:])))
    else:
        if parts and re.match(r"^[wx]\d+$|^sp$", parts[0]): d |= set(regs(parts[0]))
        for p in parts[1:]: u |= set(regs(p))
        if parts and not re.match(r"^[wx]\d+$|^sp$", parts[0]): u |= set(regs(parts[0]))
        if op in ("csel", "csinc", "csinv", "csneg", "cinc", "cset", "csetm", "cneg", "adcs", "adc", "sbc", "sbcs") or op.startswith("cs"): pass
        if base in ("movk", "bfi", "bfxil", "bfm"): u |= d
    if "]!" in ops or re.search(r"\],\s*#", ops):  # writeback
        b = regs(ops[ops.index("["):ops.index("]")]); d |= set(b); u |= set(b)
    d.discard(32); u.discard(32)
    return d, u
def succ(a):
    op, ops = ins[a]; i = order.index(a); nxt = order[i + 1] if i + 1 < len(order) else None
    if op == "ret" or op == "br": return []
    if op in ("b",): return [int(ops, 16)]
    if op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
        return [int(ops.split(",")[-1], 16), nxt]
    return [nxt]
live = {a: set() for a in order}
ch = True
while ch:
    ch = False
    for a in reversed(order):
        d, u = du(a)
        out = set()
        for s in succ(a):
            if s in live: out |= live[s]
        new = u | (out - d)
        if new != live[a]: live[a] = new; ch = True
for x in sys.argv[4:]:
    a = int(x, 0); print(hex(a), " ".join(f"x{r}" if r < 31 else "sp" for r in sorted(live[a])))
