#!/usr/bin/env python3
"""Patch a candidate function in place into a copy of an ELF .so.
usage: patch.py IN.so OUT.so ADDR SIZE CAND.s [ADDR SIZE CAND.s ...]
The candidate must be position independent (only internal PC-relative branches) and fit in SIZE bytes;
the rest of the original range is filled with udf #0 (unreachable)."""
import os, shutil, struct, subprocess, sys, tempfile
src, dst = sys.argv[1], sys.argv[2]
args = sys.argv[3:]
shutil.copyfile(src, dst); os.chmod(dst, 0o755)
data = bytearray(open(dst, "rb").read())
e_phoff, = struct.unpack_from("<Q", data, 0x20); e_phentsize, e_phnum = struct.unpack_from("<HH", data, 0x36)
def off(va):
    for i in range(e_phnum):
        p = e_phoff + i * e_phentsize
        typ, flags, o, v, pa, fs, ms, al = struct.unpack_from("<IIQQQQQQ", data, p)
        if typ == 1 and v <= va < v + fs: return va - v + o
    sys.exit(f"{va:#x} not in a PT_LOAD")
with tempfile.TemporaryDirectory() as t:
    for i in range(0, len(args), 3):
        va, size, cand = int(args[i], 0), int(args[i + 1], 0), args[i + 2]
        subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", cand, "-o", f"{t}/c.o"], check=True)
        r = subprocess.run(["llvm-readelf", "-r", f"{t}/c.o"], capture_output=True, text=True).stdout
        if "R_AARCH64" in r: sys.exit(f"{cand}: has relocations")
        subprocess.run(["llvm-objcopy", "-O", "binary", "-j", ".text", f"{t}/c.o", f"{t}/c.bin"], check=True)
        code = open(f"{t}/c.bin", "rb").read()
        if len(code) > size: sys.exit(f"{cand}: {len(code)} bytes > {size}")
        o = off(va)
        data[o:o + size] = code + b"\x00\x00\x00\x00" * ((size - len(code)) // 4)
        print(f"patched {cand} at {va:#x} ({len(code)}/{size} bytes)")
open(dst, "wb").write(data)
