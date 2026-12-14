#!/usr/bin/env python3
"""An identity certificate for an in-place patch of a leaf AArch64 function whose loop heads lie outside the
patched bytes: a cut at every loop head (the target of a backward branch), the same address on both sides,
binding every general register and every vector-register half (`vJ.d0`, `vJ.d1`) live there in the original
to one variable shared by the two sides. Liveness is computed on the original's code (llvm-objdump text).
usage: idcert.py LIB START SIZE [--skip LO:HI] [--line 'TEXT' ...] [--cut-line 'TEXT' ...] > CERT.rel
  --skip LO:HI   loop heads in [LO, HI) are not cut (the patched bytes)
  --line         a top-level certificate line (outs, pre, ...)
  --cut-line     a line added to every cut (e.g. a constant vector half: 'L v6.d0 = 0x1000000018')
  --split H:J,…  at the cut at H, vector registers J bound to separate variables on each side (lJa/lJb,
                 rJa/rJb) instead of a shared one: the patch keeps their values only up to a relation
  --fact H:TEXT  a fact at the cut at H (over those variables, e.g. equal lane sums)
  --frame F      sp at every cut is the entry sp minus F (the prologue's frame), not a variable;
                 the certificate's `frame F` (the theorem PartialEquivF F: stores through a base
                 other than sp miss [sp, sp + F))"""
import argparse, re, subprocess

ap = argparse.ArgumentParser()
ap.add_argument("lib"); ap.add_argument("start", type=lambda x: int(x, 0)); ap.add_argument("size", type=lambda x: int(x, 0))
ap.add_argument("--skip", action="append", default=[])
ap.add_argument("--line", action="append", default=[])
ap.add_argument("--cut-line", action="append", default=[])
ap.add_argument("--no-vec", action="append", default=[], help="vector register not bound (e.g. 6, stated by --cut-line)")
ap.add_argument("--split", action="append", default=[])
ap.add_argument("--fact", action="append", default=[])
ap.add_argument("--frame", type=lambda x: int(x, 0))
a = ap.parse_args()
split = {}
for x in a.split:
    h, js = x.split(":", 1); split.setdefault(int(h, 0), set()).update(int(j) for j in js.split(","))
facts = {}
for x in a.fact:
    h, t = x.split(":", 1); facts.setdefault(int(h, 0), []).append(t)
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={a.start}",
                      f"--stop-address={a.start + a.size}", a.lib], capture_output=True, text=True).stdout
ins, order = {}, []
for l in dis.splitlines():
    m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*([^<]*)", l)
    if m:
        ad = int(m.group(1), 16); ins[ad] = (m.group(2), m.group(3).strip()); order.append(ad)

# register numbering: 0..30 x, 31 sp, 32+j vj
def regs(s):
    out = [int(n) for n in re.findall(r"\b[wx](\d+)\b", s)]
    if re.search(r"\bsp\b", s): out.append(31)
    out += [32 + int(n) for n in re.findall(r"\b[vqdsbh](\d+)\b", s)]
    return out
NODEF = ("str", "stp", "stur", "strb", "strh", "sturb", "sturh", "cmp", "cmn", "tst", "ccmp", "ccmn",
         "cbz", "cbnz", "tbz", "tbnz", "b", "ret", "br", "prfm", "fcmp", "st1", "st2", "st3", "st4")
# vector ops that also read their destination (accumulate / insert)
RMW = ("mla", "mls", "ssra", "usra", "srsra", "ursra", "sadalp", "uadalp", "smlal", "smlal2", "umlal", "umlal2",
       "smlsl", "smlsl2", "umlsl", "umlsl2", "sdot", "udot", "bsl", "bit", "bif", "sli", "sri", "ins", "movk",
       "bfi", "bfxil", "bfm", "rshrn2", "shrn2", "xtn2", "sqxtn2", "sqxtun2", "uqxtn2", "sqrshrn2", "sqshrn2",
       "uqshrn2", "addhn2", "raddhn2", "subhn2", "rsubhn2")
def du(ad):
    op, ops = ins[ad]
    parts = [p.strip() for p in re.split(r",(?![^\[{]*[\]}])", ops)] if ops else []
    d, u = set(), set()
    if op == "ret": return set(), {0} | set(range(19, 32))  # the checker compares no vector register at a return
    base = op.split(".")[0]
    if base in NODEF or op.startswith("b."):
        for p in parts: u |= set(regs(p))
    elif op in ("ldp", "ldnp"):
        d |= set(regs(parts[0])) | set(regs(parts[1])); u |= set(regs(",".join(parts[2:])))
    elif op in ("ld1", "ld2", "ld3", "ld4", "ld1r"):
        d |= set(regs(parts[0])); u |= set(regs(",".join(parts[1:])))
        if "[" in parts[0].split("}")[-1] or re.search(r"\}\[\d+\]", parts[0]): u |= set(regs(parts[0]))
    else:
        if parts:
            d |= set(regs(parts[0]))
            # a lane write (mov v.s[2], w) keeps the other lanes
            if re.search(r"\]\s*$", parts[0]) and not parts[0].startswith("["): u |= set(regs(parts[0]))
        for p in parts[1:]: u |= set(regs(p))
        if op in RMW or base in RMW: u |= d
    if "]!" in ops or re.search(r"\],\s*#|\],\s*x\d+", ops):
        b = regs(ops[ops.index("["):ops.index("]")]); d |= set(b); u |= set(b)
    return d, u
def succ(ad):
    op, ops = ins[ad]; i = order.index(ad); nxt = order[i + 1] if i + 1 < len(order) else None
    if op in ("ret", "br"): return []
    if op == "b": return [int(ops, 16)]
    if op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"): return [int(ops.split(",")[-1], 16), nxt]
    return [nxt]
live = {ad: set() for ad in order}
ch = True
while ch:
    ch = False
    for ad in reversed(order):
        d, u = du(ad)
        out = set()
        for s in succ(ad):
            if s in live: out |= live[s]
        new = u | (out - d)
        if new != live[ad]: live[ad] = new; ch = True
skips = [tuple(int(x, 0) for x in s.split(":")) for s in a.skip]
heads = sorted({t for ad in order for t in succ(ad) if t is not None and t <= ad and t in ins
                and not any(lo <= t < hi for lo, hi in skips)})
print(f"# identity certificate: {len(heads)} cuts at the loop heads of [{a.start:#x}, {a.start + a.size:#x})")
for l in a.line: print(l)
# the theorem's assumption: the function's own frame is not written through an argument
if a.frame is not None: print(f"frame {a.frame}")
nov = {int(x) for x in a.no_vec}
for h in heads:
    print(f"\ncut L {h:#x} R {h:#x}")
    gs = sorted(r for r in live[h] if r <= 31 and not (r == 31 and a.frame is not None))
    vs = sorted(r - 32 for r in live[h] if r >= 32 and r - 32 not in nov)
    sp_ = split.get(h, set())
    names = [f"r{r}" for r in gs] + [f"{p}{j}{c}" for j in vs for p in (("l", "r") if j in sp_ else ("q",))
                                    for c in "ab"]
    if names: print("  vars " + " ".join(names))
    for r in gs:
        n = "sp" if r == 31 else f"x{r}"
        print(f"  L {n} = r{r}\n  R {n} = r{r}")
    for j in vs:
        for k, c in enumerate("ab"):
            l, r = (f"l{j}{c}", f"r{j}{c}") if j in sp_ else (f"q{j}{c}", f"q{j}{c}")
            print(f"  L v{j}.d{k} = {l}\n  R v{j}.d{k} = {r}")
    for t in facts.get(h, []): print(f"  fact {t}")
    if a.frame is not None:
        print(f"  L sp = sp - {a.frame}\n  R sp = sp - {a.frame}")
    free = [f"x{r}" for r in range(31) if r not in gs]
    if free: print("  L free " + " ".join(free) + "\n  R free " + " ".join(free))
    for l in a.cut_line: print("  " + l)
