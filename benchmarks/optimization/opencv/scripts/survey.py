#!/usr/bin/env python3
"""Classify the AArch64 instructions of functions in a .so against NoCompiler's relational lane layer
(docs/specification/equivalence.md §4). usage: survey.py LIB.so SYMBOL-SUBSTRING..."""
import re, subprocess, sys, collections
lib = sys.argv[1]
nm = subprocess.run(["nm", "-C", "-S", lib], capture_output=True, text=True).stdout.splitlines()
def cat(m, ops):
    if m in ("bl", "blr"): return "call"
    if re.match(r"(ld|st)[234]$", m): return "ld2-4/st2-4"
    if "[" in ops and re.search(r"v\d+\.[bhsd]\[", ops) and m not in ("ins", "mov", "dup", "umov", "smov", "ld1", "st1"): return "by-element"
    if re.match(r"(u|s)?q?r?shrn2?$|(u|s)q(r)?shrun?2?$|(sq|uq|)xtn2?$|sqxtun2?$", m) and m not in ("ushr", "sshr"): return "narrow/sat-narrow"
    if re.match(r"(u|s)q(add|sub)$|(u|s)(min|max)$|(u|s)minv|(u|s)maxv", m) and re.search(r"v\d+\.", ops): return "saturating/minmax"
    if re.match(r"(u|s)?addl?p$|(u|s)adalp$|faddp", m): return "pairwise"
    if re.match(r"(zip|uzp|trn)[12]$|ext$|tbl$|tbx$|rev(16|32|64)$", m) and re.search(r"v\d+\.", ops): return "permute"
    if re.match(r"(u|s)rhadd|(u|s)hadd|urshr|srshr|ursra|srsra", m): return "rounding/halving"
    if re.match(r"f|scvtf|ucvtf", m) and re.search(r"[vsdhq]\d", ops): return "fp"
    return None
for pat in sys.argv[2:]:
    rows = [l for l in nm if pat in l and re.match(r"^[0-9a-f]+ [0-9a-f]+ [tT] ", l)]
    for r in rows:
        a, s, _, name = r.split(" ", 3)
        a, s = int(a, 16), int(s, 16)
        dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={a}", f"--stop-address={a+s}", lib], capture_output=True, text=True).stdout
        c = collections.Counter(); n = 0; vec = 0
        for l in dis.splitlines():
            m = re.match(r"\s+[0-9a-f]+:\s+(\S+)\s*(.*)", l)
            if not m: continue
            n += 1; op, ops = m.group(1), m.group(2)
            if re.search(r"\bv\d+\.|\bq\d+\b", ops): vec += 1
            k = cat(op, ops)
            if k: c[f"{k}:{op}"] += 1
        short = re.sub(r"cv::|cpu_baseline::|\(anonymous namespace\)::|hal::", "", name)[:110]
        print(f"{a:#x} {n:5d} ins {vec:4d} vec | {short}")
        print("      ", dict(sorted(c.items())))
