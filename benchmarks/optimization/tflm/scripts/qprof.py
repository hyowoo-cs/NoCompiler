#!/usr/bin/env python3
"""Instruction counts per function of an AArch64 Linux program under qemu-aarch64 (user mode).

No perf, valgrind or TCG plugins are needed: qemu logs every translated block (`-d in_asm`, with its
instructions) and every block execution (`-d exec,nochain`); the counts are executions x block length,
attributed to the ELF symbols of the main program and of the shared libraries named with --lib
(their load base is the address of their first mapping, from qemu's `-d strace`).

usage: qprof.py [--sysroot DIR] [--lib PATH ...] [--top N] -- PROGRAM ARGS...
"""

import argparse
import bisect
import collections
import os
import re
import subprocess
import sys
import tempfile
import threading

EXEC = re.compile(r"^Trace \d+: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/")
INSN = re.compile(r"^0x([0-9a-f]+):")
OBJD = re.compile(r"^OBJD-T: ([0-9a-f]+)")
OPEN = re.compile(r'openat\(AT_FDCWD,"([^"]+)",[^)]*\) = (\d+)$')
MMAP = re.compile(r"mmap\((?:NULL|0x[0-9a-f]+),\d+,[^,]+,[^,]+,(\d+),0\) = (0x[0-9a-f]+)")


def symbols(path):
    """(start, size, name) of the defined functions of an ELF file (llvm-nm)."""
    out = subprocess.run(["llvm-nm", "-S", "--defined-only", path], capture_output=True, text=True).stdout
    syms = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] in "tTwW":
            syms.append((int(parts[0], 16), int(parts[1], 16), parts[3]))
    return sorted(syms)


def first_load_vaddr(path):
    out = subprocess.run(["llvm-readelf", "-lW", path], capture_output=True, text=True).stdout
    for line in out.splitlines():
        p = line.split()
        if p and p[0] == "LOAD":
            return int(p[2], 16) & ~0xFFF
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sysroot", default=os.path.expanduser("~/work/opencv/sysroot"))
    ap.add_argument("--lib", action="append", default=[], help="shared library to attribute (path)")
    ap.add_argument("--env", action="append", default=[], help="NAME=VALUE for the guest")
    ap.add_argument("--top", type=int, default=30)
    ap.add_argument("--blocks", action="append", default=[], help="also list the executed blocks of this function")
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd and a.cmd[0] == "--" else a.cmd

    tmp = tempfile.mkdtemp(prefix="qprof-")
    fifo = os.path.join(tmp, "log")
    os.mkfifo(fifo)
    q = ["qemu-aarch64-static", "-L", a.sysroot, "-d", "in_asm,exec,nochain,strace", "-D", fifo]
    for e in a.env:
        q += ["-E", e]
    proc = subprocess.Popen(q + cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    guest_out = []
    t = threading.Thread(target=lambda: guest_out.append(proc.stdout.read()))
    t.start()

    tb_len = {}
    execs = collections.Counter()
    fds, bases = {}, {}
    cur, n = None, 0
    with open(fifo, errors="replace") as f:
        for line in f:
            if line.startswith("Trace"):
                m = EXEC.match(line)
                if m:
                    execs[int(m.group(1), 16)] += 1
                continue
            m = INSN.match(line)
            if m:
                if cur is None:
                    cur, n = int(m.group(1), 16), 0
                continue
            m = OBJD.match(line)
            if m:
                # qemu >= 9 logs a block's bytes as hex (8 digits per A64 instruction)
                n += len(m.group(1)) // 8
                continue
            if cur is not None and not line.strip():
                tb_len[cur] = n
                cur = None
                continue
            m = OPEN.search(line)
            if m:
                fds[m.group(2)] = os.path.basename(m.group(1))
                continue
            m = MMAP.search(line)
            if m and m.group(1) in fds:
                bases.setdefault(fds.pop(m.group(1)), int(m.group(2), 16))
    proc.wait()
    t.join()
    sys.stderr.write(guest_out[0].decode(errors="replace")[-2000:])

    # attribution: the main program at its link address (ET_EXEC), each --lib at the address of its
    # first file mapping (offset 0) minus its first load's link address
    sys.stderr.write(f"bases: { {k: hex(v) for k, v in bases.items()} }\n")
    images = [(0, cmd[0])]
    for lib in a.lib:
        b = bases.get(os.path.basename(lib))
        if b is None:
            sys.exit(f"{lib}: not mapped by the program")
        images.append((b - first_load_vaddr(lib), lib))
    resolved = []
    for base, path in images:
        syms = symbols(path)
        resolved.append(([base], syms, [x[0] for x in syms], os.path.basename(path)))
    table = collections.Counter()
    total = 0
    blocks = []
    for pc, cnt in execs.items():
        ins = cnt * tb_len.get(pc, 0)
        total += ins
        name = "?"
        for bases, syms, starts, tag in resolved:
            for b in bases:
                i = bisect.bisect_right(starts, pc - b) - 1
                if i >= 0 and pc - b < syms[i][0] + max(syms[i][1], 4):
                    name = f"{tag}:{syms[i][2]}"
                    break
            if name != "?":
                break
        table[name] += ins
        if name.split(":", 1)[-1] in a.blocks:
            blocks.append((ins, cnt, tb_len.get(pc, 0), name, pc - b))
    print(f"total instructions: {total}")
    for name, ins in table.most_common(a.top):
        print(f"{ins:>14} {100.0 * ins / total:6.2f}%  {name}")
    for ins, cnt, n, name, off in sorted(blocks, reverse=True)[: a.top]:
        print(f"  block {name} +{off:#x} (link address): {n} insns x {cnt} = {ins}")
    print(f"exit: {proc.returncode}")


if __name__ == "__main__":
    main()
