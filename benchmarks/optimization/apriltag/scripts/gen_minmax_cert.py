#!/usr/bin/env python3
"""Certificate for do_minmax_task with a cut inside the loop body.

The original keeps a running min and max in a cmp/csel chain over the 16 bytes of a tile; each step
mentions the previous value twice, so one loop-body segment is a 2^15-node term tree. A second cut
after the first 8 bytes (left +0x104, right before the vector loads) splits it: the running min/max
become cut variables, stated as facts over the 8 loaded bytes."""
import sys

def row(r):
    # as the original computes each row's address: rows r9/r10 before the second cut as
    # (r + r15) + buf, rows r11/r12 after it from the cut's buf term as buf + (r + r15); written
    # alike, each byte is one atom for the checker (it does not normalise inside load addresses)
    if r in ("r9", "r10"):
        return f"({r} + r15) + ld(M1, r8 + 16)"
    return f"ld(M1, r8 + 16) + ({r} + r15)"

def byte(r, i):
    return f"lbu(M1, {row(r)} + {i})" if i else f"lbu(M1, {row(r)})"

b = [byte("r9", i) for i in range(4)] + [byte("r10", i) for i in range(4)]
mn = f"ite({b[1]} <u {b[0]}, {b[1]}, {b[0]})"
mx = f"ite({b[0]} <u {b[1]}, {b[1]}, {b[0]})"
for x in b[2:]:
    mn = f"ite({x} <u {mn}, {x}, {mn})"
    mx = f"ite({mx} <u {x}, {x}, {mx})"

regs = ["x0", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15"]
vs = " ".join("r" + r[1:] for r in regs)
out = ["outs", "zone 0", "nosearch", "", "cut L do_minmax_task+0x58 R do_minmax_task+0x58", f"  vars {vs}"]
for r in regs:
    out += [f"  L {r} = r{r[1:]}", f"  R {r} = r{r[1:]}"]
out += ["  L free x1 x2 x3 x4 x5 x6 x7 x16 x17 x18", "  R free x1 x2 x3 x4 x5 x6 x7 x16 x17 x18"]
out += ["", "cut L do_minmax_task+0x104 R do_minmax_task+0x60", f"  vars {vs} vmin vmax"]
for r in regs:
    out += [f"  L {r} = r{r[1:]}", f"  R {r} = r{r[1:]}"]
out += [
    "  L x16 = ld(M1, r8 + 16)",
    f"  L x18 = {row('r11')}",
    f"  L x2 = {byte('r11', 0)}",
    "  L x3 = vmin",
    "  L x17 = vmax",
    "  L free x1 x4 x5 x6 x7",
    "  R x16 = ld(M1, r8 + 16) + r15",
    "  R free x1 x2 x3 x4 x5 x6 x7 x17 x18",
    f"  fact vmin == {mn}",
    f"  fact vmax == {mx}",
]
# third cut: both sides have the tile's min and max in general registers, before the stores
# (left +0x1b0; right at .Ldo_minmax_task_store, the candidate's offset given as argv[1])
b16 = b + [byte("r11", i) for i in range(4)] + [byte("r12", i) for i in range(4)]
# balanced: a chain mentions the running value twice per step (2^16 leaves written out)
def tree(xs, lo):
    if len(xs) == 1:
        return xs[0]
    a, c = tree(xs[: len(xs) // 2], lo), tree(xs[len(xs) // 2 :], lo)
    return f"ite({a} <u {c}, {a}, {c})" if lo else f"ite({a} <u {c}, {c}, {a})"
mn16, mx16 = tree(b16, True), tree(b16, False)
rc = sys.argv[1] if len(sys.argv) > 1 else None
if rc:
    # one min and one max for both sides (the stores then store the same terms): the left
    # registers pin them, the right registers' equality is a bit-level goal
    out += ["", f"cut L do_minmax_task+0x1b0 R do_minmax_task+{rc}", f"  vars {vs} vmin vmax"]
    for r in regs:
        t = "r15 + 4" if r == "x15" else f"r{r[1:]}"
        out += [f"  L {r} = {t}", f"  R {r} = {t}"]
    out += [
        "  L x1 = ld(M1, r0 + 16)",
        "  R x1 = ld(M1, r0 + 16)",
        "  L x16 = vmax",
        "  L x18 = vmin",
        "  R x17 = vmax",
        "  R x18 = vmin",
        "  L free x2 x3 x4 x5 x6 x7 x17",
        "  R free x2 x3 x4 x5 x6 x7 x16",
        f"  fact vmin == {mn16}",
        f"  fact vmax == {mx16}",
    ]
# each cut has its own memory variable (the k-th cut's is M<k>): the terms above say M1, so the
# second cut's say M2 and the third's M3
text, blocks = "\n".join(out) + "\n", []
for k, blk in enumerate(text.split("\ncut ")):
    blocks.append(blk.replace("M1,", f"M{k},") if k > 1 else blk)
sys.stdout.write("\ncut ".join(blocks))
