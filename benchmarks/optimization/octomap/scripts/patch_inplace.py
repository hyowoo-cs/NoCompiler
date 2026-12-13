#!/usr/bin/env python3
"""Write candidates in place into a copy of liboctomap: the deliverable a proof binds to.
usage: patch_inplace.py ORIG.so OUT.so MANGLED=CAND.s [MANGLED=CAND.s ...]

Each candidate is assembled on its own (clang, AArch64) and must be position independent (no
relocations: its branches stay inside it) and no larger than the original function (the symbol's
st_size). Its bytes overwrite the function's from its first byte; the rest of the function's bytes
become `udf #0`. Nothing else in the file changes (checked: the bytes differ only inside the patched
functions), so `nocompiler equiv prove ORIG.so:F OUT.so:F --in-place` can bind the equivalence
proof to the two files."""
import os, re, shutil, struct, subprocess, sys, tempfile

orig, out = sys.argv[1], sys.argv[2]
pairs = [a.split("=", 1) for a in sys.argv[3:]]
data = bytearray(open(orig, "rb").read())

def syms():
    r = {}
    for l in subprocess.run(["llvm-nm", "-S", "--defined-only", orig], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if len(p) == 4: r[p[3]] = (int(p[0], 16), int(p[1], 16))
    return r

def file_off(va):
    phoff, = struct.unpack_from("<Q", data, 0x20); phent, phnum = struct.unpack_from("<HH", data, 0x36)
    for k in range(phnum):
        t, fl, o, v, pa, fs, ms, al = struct.unpack_from("<IIQQQQQQ", data, phoff + k * phent)
        if t == 1 and v <= va < v + fs: return va - v + o
    sys.exit(f"{va:#x}: not in a PT_LOAD")

S = syms()
regions = []
with tempfile.TemporaryDirectory() as t:
    for m, cand in pairs:
        if m not in S: sys.exit(f"{m}: no such symbol in {orig}")
        va, size = S[m]
        obj = f"{t}/c.o"
        subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", cand, "-o", obj], check=True)
        rel = subprocess.run(["llvm-readelf", "-r", obj], capture_output=True, text=True).stdout
        if re.search(r"Relocation section", rel): sys.exit(f"{cand}: has relocations (not position independent)")
        subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", obj, f"{t}/c.bin"], check=True)
        code = open(f"{t}/c.bin", "rb").read()
        if len(code) > size: sys.exit(f"{cand}: {len(code)} bytes > {size} bytes of {m}")
        off = file_off(va)
        data[off:off + size] = code + b"\0" * (size - len(code))
        regions.append((off, off + size))
        print(f"{m}: {va:#x} {len(code)}/{size} bytes")
old = open(orig, "rb").read()
diff = [i for i in range(len(old)) if old[i] != data[i]]
assert all(any(lo <= i < hi for lo, hi in regions) for i in diff), "bytes changed outside the patched functions"
open(out, "wb").write(data)
os.chmod(out, 0o755)
print(f"{out}: {len(diff)} bytes changed")
