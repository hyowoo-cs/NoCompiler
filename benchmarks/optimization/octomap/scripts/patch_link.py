#!/usr/bin/env python3
"""Build a patched OctoMap (library and test executables) that runs the candidates.
usage: patch_link.py OUTDIR MANGLED=CAND.s [MANGLED=CAND.s ...]

- Each candidate's global symbol is renamed nc_cand_<i> and assembled. liboctomap and every test
  executable are relinked (OctoMap's own link lines, from ninja) with the candidate objects appended, so
  the compiler's code keeps its bytes. Template instantiations (OcTreeBaseImpl<OcTreeNode,...>::
  isNodeCollapsible, computeRayKeys, ...) have a copy in each executable that interposes the library's,
  so every copy is patched.
- In each linked file, the entry of every MANGLED function it defines is overwritten with `b nc_cand_<i>`.
- A candidate may branch to `__nc_orig+OFF` (OFF bytes into the original function in the same file: a cold
  error path shared with the original); the branch is assembled as a placeholder and rewritten here.
- Writes OUTDIR/CTestTestfile.cmake (OctoMap's tests with the patched executables): run
  `QEMU_LD_PREFIX=~/work/opencv/sysroot QEMU_SET_ENV=LD_LIBRARY_PATH=OUTDIR ctest` in OUTDIR."""
import os, re, shlex, struct, subprocess, sys
B = os.path.expanduser("~/work/octomap/build")
out = os.path.abspath(sys.argv[1]); os.makedirs(out, exist_ok=True)
pairs = [a.split("=", 1) for a in sys.argv[2:]]

objs = []
for i, (mangled, cand) in enumerate(pairs):
    s = open(cand).read()
    g = re.search(r"^\s*\.globl\s+(\w+)", s, re.M).group(1)
    s = re.sub(rf"\b{g}\b", f"nc_cand_{i}", s)
    k = [0]
    def fix(mm):
        k[0] += 1
        lab = f"nc_fix_{i}_{k[0]}_{int(mm.group(2), 0):x}"
        return f"    .globl {lab}\n{lab}:\n    b{mm.group(1) or ''} ."
    s = re.sub(r"^\s*b(\.\w+)?\s+__nc_orig\+(0x[0-9a-fA-F]+|\d+)\s*$", fix, s, flags=re.M)
    open(f"{out}/cand{i}.s", "w").write(s)
    subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", f"{out}/cand{i}.s", "-o", f"{out}/cand{i}.o"], check=True)
    objs.append(f"{out}/cand{i}.o")

def link_line(target):
    cmds = subprocess.run(["ninja", "-C", B, "-t", "commands", target], capture_output=True, text=True).stdout.splitlines()
    l = [c for c in cmds if " -o " in c and "cmake_symlink" not in c][-1]
    return shlex.split(l.removeprefix(": && ").removesuffix(" && :"))

def nm(f):
    r = {}
    for l in subprocess.run(["llvm-nm", f], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if len(p) == 3: r[p[2]] = int(p[0], 16)
    return r

def patch(f):
    syms = nm(f)
    data = bytearray(open(f, "rb").read())
    ph, = struct.unpack_from("<Q", data, 0x20); pe, pn = struct.unpack_from("<HH", data, 0x36)
    def off(va):
        for k in range(pn):
            t, fl, o, v, pa, fs, ms, al = struct.unpack_from("<IIQQQQQQ", data, ph + k * pe)
            if t == 1 and v <= va < v + fs: return va - v + o
        sys.exit(f"{va:#x} not loaded")
    def branch(at, to):
        ins, = struct.unpack_from("<I", data, off(at))
        d = (to - at) // 4
        if ins & 0xfc000000 == 0x14000000: ins = 0x14000000 | (d & 0x3ffffff)
        elif ins & 0xff000010 == 0x54000000: ins = (ins & 0xff00001f) | ((d & 0x7ffff) << 5)
        else: sys.exit(f"{at:#x}: not a branch")
        struct.pack_into("<I", data, off(at), ins)
    for i, (m, cand) in enumerate(pairs):
        if m not in syms: continue
        src, dst = syms[m], syms[f"nc_cand_{i}"]
        struct.pack_into("<I", data, off(src), 0x14000000)
        branch(src, dst)
        fixes = [(s, a) for s, a in syms.items() if re.match(rf"nc_fix_{i}_\d+_[0-9a-f]+$", s)]
        for s, a in fixes: branch(a, src + int(s.rsplit("_", 1)[1], 16))
        print(f"{os.path.basename(f)}: {m[:60]}… {src:#x} -> nc_cand_{i} {dst:#x}" + (f" ({len(fixes)} fix-ups)" if fixes else ""))
    open(f, "wb").write(data)

# the library
argv = link_line("octomap")
argv[argv.index("-o") + 1] = f"{out}/liboctomap.so.2.0.1"
subprocess.run(argv + objs, cwd=B, check=True)
patch(f"{out}/liboctomap.so.2.0.1")
for l in ("liboctomap.so.2.0", "liboctomap.so"):
    if os.path.lexists(f"{out}/{l}"): os.remove(f"{out}/{l}")
    os.symlink("liboctomap.so.2.0.1", f"{out}/{l}")
# the test executables (linked against the patched library)
ctest = open(f"{B}/src/testing/CTestTestfile.cmake").read()
exes = sorted(set(re.findall(rf"{re.escape(B)}/src/testing/(\w+)", ctest)))
for e in exes:
    argv = link_line(e)
    argv[argv.index("-o") + 1] = f"{out}/{e}"
    argv = [f"{out}/liboctomap.so.2.0.1" if a == "liboctomap.so.2.0.1" else a for a in argv]
    subprocess.run(argv + objs, cwd=B, check=True)
    patch(f"{out}/{e}")
open(f"{out}/CTestTestfile.cmake", "w").write(ctest.replace(f"{B}/src/testing/", f"{out}/"))
