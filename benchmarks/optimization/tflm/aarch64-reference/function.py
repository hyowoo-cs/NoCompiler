"""Relational induction checker for the pinned Linux/AArch64 baseline_add pair.

Capstone supplies the instructions. The interpreter below only implements the
forms present in these two images. Loads/stores are checked as ordered events,
so inputs need not be immutable, or disjoint from the output.
"""
import copy
import hashlib
import re
import sys
from pathlib import Path

import capstone
import z3 as z


def bv(x, bits=64):
    return z.BitVecVal(x, bits)


def low(x, bits=32):
    return z.Extract(bits-1, 0, x)


def extend(x):
    return z.ZeroExt(64-x.size(), x)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def prove(label, claim, *premises):
    solver = z.Solver()
    solver.set(timeout=30000)
    solver.add(*premises, z.Not(claim))
    answer = solver.check()
    if answer != z.unsat:
        raise RuntimeError(f"{label}: {answer}: " + str(
            solver.model() if answer == z.sat else solver.reason_unknown()))
    print("proved", label, flush=True)


ENTRY = 0x103a0
LEFT, RIGHT = 0x104cc, 0x103f8
# These hashes fix .text at file offset 0x3a0 and baseline_add at its start.
HASHES = [
    "e91d35be35c5b21395adb1e07ceca2748b1ff7c47fd13024e18870b51e7db32b",
    "a0af7f023ea2d75273393410b04b9698eac912e9f2f8c61b60c7961dceb233a2",
]


def program(path, digest):
    data = Path(path).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, "unexpected ELF")
    md = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_LITTLE_ENDIAN)
    return {i.address: i for i in md.disasm(data[0x3a0:0x57c], ENTRY)
            if i.mnemonic != "udf"}


# Shared observations at an arbitrary iteration. P is stable because all
# output writes are disjoint from the parameter object. The bytes are fresh
# at each induction step, including for in-place or overlapping buffers.
initial = {f"x{k}": z.BitVec(f"X{k}", 64) for k in range(31)}
initial["sp"] = z.BitVec("SP", 64)
params = {k: z.BitVec(f"P{k}", 32) for k in range(4, 52, 4)}
a, b = z.BitVecs("a b", 8)
index = z.BitVec("index", 64)
count = extend(low(initial["x0"]))
valid = [z.ULE(-params[k], 31) for k in (20, 32, 40)]
loop = [low(count) > 0, z.ULT(index, count), *valid]


def key(reg):
    if reg.startswith("w"):
        return "x" + reg[1:]
    if reg.startswith("v"):
        require(reg.endswith(".2s"), reg)
        return "s" + reg[1:-3]
    return reg


def imm(s):
    require(s.startswith("#"), s)
    return int(s[1:], 0)


class State:
    def __init__(self, code):
        self.code = code
        self.pc = ENTRY
        self.r = initial.copy()
        self.flags = {}
        self.events = []
        self.frame = None
        self.path = z.BoolVal(True)
        self.seen = set()

    def read(self, reg, bits=64):
        if reg.startswith("#"):
            return bv(imm(reg), bits)
        value = self.r[key(reg)]
        return low(value) if reg != "sp" and reg.startswith(("w", "s", "v")) else value

    def put(self, reg, val):
        if reg != "sp" and reg.startswith(("w", "s", "v")):
            val = extend(low(val))
        require(val.size() == 64, reg)
        self.r[key(reg)] = z.simplify(val)

    def memory(self, op, text):
        match = re.fullmatch(r"(.+), \[(\w+)(?:, ([^\]]+))?\](!)?(?:, (#\w+))?", text)
        regs, base, offset, pre, post = match.groups()
        regs = regs.split(", ")
        addr = self.read(base) + (self.read(offset) if offset else bv(0))
        addr = z.simplify(addr)
        if pre:
            self.put(base, addr)
        if post:
            self.put(base, addr + imm(post))
        if op == "stp":
            self.frame = (addr, *(self.read(r) for r in regs))
            self.events.append(("save", *self.frame))
        elif op == "ldp" and base == "sp":
            self.events.append(("restore", addr))
            for reg, value in zip(regs, self.frame[1:], strict=True):
                self.put(reg, value)
        elif op in ("ldp", "ldr"):
            require(base == "x1" and not post and not pre, text)
            for k, reg in enumerate(regs):
                off = imm(offset) + k*4
                self.events.append(("param", addr + k*4, off))
                self.put(reg, params[off])
        elif op == "ldrsb":
            require(base in ("x2", "x3"), text)
            self.events.append(("input", addr, base))
            self.put(regs[0], z.SignExt(24, a if base == "x2" else b))
        elif op == "strb":
            self.events.append(("output", addr, low(self.read(regs[0]), 8)))
        else:
            raise ValueError(op)

    def step(self):
        ins = self.code[self.pc]
        self.seen.add(self.pc)
        self.pc += 4
        op, text = ins.mnemonic, ins.op_str
        if op in ("ldp", "stp", "ldr", "ldrsb", "strb"):
            self.memory(op, text)
            return
        args = text.split(", ")
        dst = args[0]
        bits = 32 if dst.startswith("w") else 64
        val = lambda i: self.read(args[i], bits)
        if op == "ret":
            require(not text, "unexpected return register")
            self.pc = None
        elif op == "b":
            self.pc = imm(dst)
        elif op.startswith("b.") or op in ("cbz", "cbnz"):
            if op.startswith("b."):
                cond = self.flags[op[2:]]
            else:
                cond = (val(0) == 0) if op == "cbz" else (val(0) != 0)
            return cond, imm(args[-1])
        elif op in ("cmp", "ccmp"):
            x, y = val(0), val(1)
            if op == "ccmp":
                require(args[2:] == ["#0", "eq"], text)
                self.flags = {"eq": z.And(self.flags["eq"], x == y)}
            else:
                self.flags = {"eq": x == y, "ne": x != y, "lt": x < y,
                              "ge": x >= y, "le": x <= y, "gt": x > y}
        elif op in ("mov", "fmov"):
            self.put(dst, val(1))
        elif op == "neg":
            self.put(dst, -val(1))
        elif op == "sxtw":
            self.put(dst, z.SignExt(32, val(1)))
        elif op in ("add", "adds", "sub", "subs", "and"):
            x, y = val(1), val(2)
            if len(args) == 4:
                require(args[3] == "lsr #31", text)
                y = z.LShR(y, 31)
            r = x & y if op == "and" else x+y if op.startswith("add") else x-y
            self.put(dst, r)
            if op in ("adds", "subs"):
                self.flags = {"mi": r < 0, "ne": r != 0, "eq": r == 0}
        elif op in ("lsl", "asr"):
            n = val(2) & (bits-1)
            self.put(dst, val(1) << n if op == "lsl" else val(1) >> n)
        elif op in ("csel", "cset", "cinc"):
            test = self.flags[args[-1]]
            if op == "csel":
                r = z.If(test, val(1), val(2))
            elif op == "cset":
                r = z.If(test, bv(1, bits), bv(0, bits))
            else:
                r = z.If(test, val(1)+1, val(1))
            self.put(dst, r)
        else:
            raise ValueError(f"unexpected {op} {text}")


def paths(s, stops, fuel=128):
    """Exhaust both successors of every branch until the next cut or RET."""
    while s.pc is not None and s.pc not in stops:
        require(fuel > 0, "unexpected cycle")
        fuel -= 1
        branch = s.step()
        if branch:
            cond, target = branch
            other = copy.copy(s)
            other.r, other.events = s.r.copy(), s.events.copy()
            other.pc = target
            other.path = z.And(s.path, cond)
            s.path = z.And(s.path, z.Not(cond))
            yield from paths(other, stops, fuel)
    yield s


def one(s, pc):
    result, = paths(s, {pc})
    require(result.pc == pc, "wrong cut")
    return result


def observations(s):
    # A void Linux AAPCS64 call. No instructions touch v8-v15.
    require(s.pc is None, "missing RET")
    return z.And([s.r[k] == initial[k] for k in
                  ["sp"] + [f"x{i}" for i in range(19, 31)]])


def check_events(s, order):
    actual = []
    for kind, addr, *extra in s.events:
        if kind == "param":
            expected = initial["x1"] + extra[0]
        elif kind == "input":
            actual.append(extra[0])
            expected = initial[extra[0]] + index
        elif kind == "output":
            actual.append(kind)
            expected = initial["x4"] + index
        else:
            actual.append(kind)
            expected = initial["sp"] - 16
        require(z.is_true(z.simplify(addr == expected)), f"{kind}: {addr} != {expected}")
    require(actual == order, str(actual))
    s.events = []


def start(code, head):
    s = State(code)
    empty, full = sorted(paths(s, {head}), key=lambda x: x.pc is not None)
    require(full.pc == head, "missing loop")
    check_events(empty, [])
    prove(f"{head:x} entry and empty return", z.And(
        empty.path == (low(count) <= 0), full.path == (low(count) > 0),
        observations(empty)))
    check_events(full, ["save"] if head == LEFT else [])
    if head == LEFT:
        addr, fp, lr = full.frame
        prove("private save slot", z.And(addr == initial["sp"]-16,
              fp == initial["x29"], lr == initial["x30"]))
    full.path = z.BoolVal(True)
    return full


def invariant(s, i):
    # Use actual prologue results for loop constants. Forget all scratch
    # registers and flags. Any read before a new definition fails closed.
    r = s.r.copy()
    if s.pc == LEFT:
        scratch = [0, 5, 13, 14, 15, 16, 17, 18, 30]
        r["x6"] = i
    else:
        scratch = [1, 17, 18]
        r.pop("s3", None)
        # Only W0 holds the countdown. Never rely on the incoming high bits.
        r["x0"] = z.Concat(z.BitVec("w0_high", 32), low(count-i))
        for k in ("x2", "x3", "x4"):
            r[k] = initial[k] + i
    for k in scratch:
        del r[f"x{k}"]
    return r


def agrees(s, inv):
    return z.And([low(s.r[k]) == low(v) if k == "x0" else s.r[k] == v
                  for k, v in inv.items()])


def head_state(s):
    prove(f"{s.pc:x} invariant initialization", agrees(s, invariant(s, bv(0))), low(count) > 0)
    cur = copy.copy(s)
    cur.r, cur.flags, cur.events = invariant(s, index), {}, []
    return cur


def multiply(l, r, name):
    """Cut the nonlinear product with the signed 32-bit product range.

    The two operations consume the same pair in reverse order. The product
    reaches 2^62 exactly for MIN*MIN. All other products lie in the closed
    interval proved in Rdm.productBound. Over-approximate by that interval.
    """
    def operands(s, op):
        ins = s.code[s.pc]
        require(ins.mnemonic == op, ins.mnemonic)
        s.seen.add(s.pc)
        s.pc += 4
        d, x, y = ins.op_str.split(", ")
        return d, s.read(x), s.read(y)

    ld, mul, x = operands(l, "smull")
    rd, y, factor = operands(r, "sqrdmulh")
    prove(name+" operands", z.And(x == y, mul == factor))
    require(z.eq(z.simplify(x), z.simplify(y)) and z.eq(z.simplify(mul), z.simplify(factor)),
            "cannot share different product operands")
    p = z.BitVec("product_"+name, 64)
    overflow = z.And(x == 0x80000000, mul == 0x80000000)
    bound = (1 << 62) - (1 << 31)
    domain = z.If(overflow, p == 1 << 62, z.And(p >= -bound, p <= bound))
    l.put(ld, p)
    # SQRDMULH lane zero. The only subsequent vector read is FMOV Wd,S3.
    r.put(rd, z.If(p == 1 << 62, bv(0x7fffffff), (p + (1 << 30)) >> 31))
    return domain, x, mul


def merge(s, stop):
    left, right = paths(s, {stop})
    require(left.pc == right.pc == stop, "bad join")
    for a, b in zip(left.events, right.events, strict=True):
        require(a[0] == b[0] and z.eq(a[1], b[1]) and a[2:] == b[2:], "different reads")
    prove(f"{stop:x} path coverage", z.Xor(left.path, right.path))
    # The only values carried across a join are registers defined on both paths.
    left.r = {k: z.simplify(z.If(left.path, v, right.r[k]))
              for k, v in left.r.items() if k in right.r}
    left.path, left.flags = z.BoolVal(True), {}
    return left


def verify(original, candidate):
    stages = {}
    left, right = start(original, LEFT), start(candidate, RIGHT)
    l, r = head_state(left), head_state(right)
    for name, lm, rm, lj, rj, lr, rr in [
        ("input1", 0x104ec, 0x10408, 0x103f8, 0x10428, "w5", "w17"),
        ("input2", 0x103fc, 0x10438, 0x10448, 0x10458, "w0", "w18"),
    ]:
        l, r = one(l, lm), one(r, rm)
        domain, x, mul = multiply(l, r, name)
        l, r = merge(l, lj), merge(r, rj)
        prove(name+" rounded", l.read(lr) == r.read(rr), domain, *loop)
        stages[name] = (x, mul, l.read(lr), r.read(rr))
        # Generalize the equal intermediate before the next multiply.
        value = z.BitVec(name, 32)
        l.put(lr, value)
        r.put(rr, value)

    l, r = one(l, 0x10454), one(r, 0x10460)
    domain, x, mul = multiply(l, r, "output")
    r = merge(r, 0x10480)
    normal, special = sorted(paths(l, {0x104a8, 0x10540}), key=lambda s: s.pc)
    prove("output path coverage", z.Xor(normal.path, special.path))
    for s in (normal, special):
        prove(f"{s.pc:x} output", s.read("w0") == r.read("w17"), domain, s.path, *loop)

    stages["output"] = (x, mul, z.If(normal.path, normal.read("w0"), special.read("w0")), r.read("w17"))
    rounded = z.BitVec("rounded", 32)
    r.put("w17", rounded)
    r = one(r, 0x10494)
    for s, stop in [(normal, 0x104bc), (special, 0x10554)]:
        s.put("w0", rounded)
        one(s, stop)
        prove(f"{stop:x} clamp", s.read("w0") == r.read("w17"))

    clamp = (low(normal.read("w0"), 8), low(r.read("w17"), 8))
    require(z.eq(z.simplify(clamp[0]), z.simplify(low(special.read("w0"), 8))),
            "overflow path uses a different clamp")
    # Both original tails and the new tail write one identical byte. Check
    # addresses, return / back edge, stack restore, and the next invariant.
    for s, base, src in [(normal, left, "w0"), (special, left, "w0"), (r, right, "w17")]:
        label = f"{s.pc:x}"
        s.path = z.BoolVal(True)
        value = low(s.read(src), 8)
        done, more = sorted(paths(s, {base.pc}), key=lambda st: st.pc is not None)
        require(more.pc == base.pc, "wrong back edge")
        for branch, tail in [("exit", done), ("continue", more)]:
            out, = [e[2] for e in tail.events if e[0] == "output"]
            prove(f"{label} {branch} stored byte", out == value)
            restore = tail is done and base is left
            check_events(tail, ["x2", "x3", "output"] + (["restore"] if restore else []))
        prove(label+" return and induction", z.And(
            done.path == (index+1 == count), more.path == z.ULT(index+1, count),
            observations(done), agrees(more, invariant(base, index+1)),
            z.ULT(count-(index+1), count-index)), *loop)
    for s in (left, right):
        require(s.seen == set(s.code), f"unvisited instructions: {set(s.code)-s.seen}")
    return stages, clamp


if __name__ == "__main__":
    from emit_add import emit
    orig, patch, output = sys.argv[1:]
    stages, clamp = verify(program(orig, HASHES[0]), program(patch, HASHES[1]))
    emit(Path(output), stages, clamp)
    print("baseline_add: entry, induction, termination and return checks passed")
