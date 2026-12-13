#!/usr/bin/env python3
"""Which functions of the GStreamer libraries execute, and how often (qemu exec trace, translation blocks).
usage: hot.py OUT_PREFIX -- CMD...   (CMD runs under qemu-aarch64-static; it must print /proc/self/maps to
stderr, as harness/survey.c does with SURVEY_MAPS=1). Prints per function: TB executions, library.
Counts are TB executions (not instructions): a hotness ranking, not a profile."""
import bisect, collections, os, re, subprocess, sys, tempfile, threading
out = sys.argv[1]; cmd = sys.argv[sys.argv.index("--") + 1:]
W = os.path.expanduser(os.environ.get("WORK", "~/work/gstreamer"))
SYS = os.path.expanduser(os.environ.get("SYSROOT", "~/work/opencv/sysroot"))
LIB = os.environ.get("LIBDIR", f"{W}/prefix/lib")
d = tempfile.mkdtemp(); fifo = f"{d}/trace"; os.mkfifo(fifo)
counts = collections.Counter()
def reader():
    with open(fifo) as f:
        for l in f:
            if l.startswith("Trace"):
                counts[int(l.split("[", 1)[1].split("/")[1], 16)] += 1
t = threading.Thread(target=reader); t.start()
env = dict(os.environ, LD_LIBRARY_PATH=LIB, SURVEY_MAPS="1")
r = subprocess.run(["qemu-aarch64-static", "-L", SYS, "-d", "exec,nochain", "-D", fifo] + cmd, env=env,
                   capture_output=True, text=True)
t.join()
maps = []
for l in r.stderr.splitlines():
    m = re.match(r"([0-9a-f]+)-([0-9a-f]+) (\S+) ([0-9a-f]+) \S+ \d+\s+(/\S+\.so[^ ]*)$", l)
    if m and "x" in m.group(3):
        maps.append((int(m.group(1), 16), int(m.group(2), 16), int(m.group(4), 16), m.group(5)))
syms = {}
def symtab(path):
    if path not in syms:
        nm = subprocess.run(["llvm-nm", "--defined-only", path], capture_output=True, text=True).stdout
        s = sorted((int(a, 16), n) for a, t_, n in (x.split(None, 2) for x in nm.splitlines() if len(x.split()) == 3) if t_ in "tT")
        syms[path] = ([a for a, _ in s], [n for _, n in s])
    return syms[path]
fn = collections.Counter()
# the load bias: the first mapping of the file (offset 0) is at the image's address 0
base = {}
for l in r.stderr.splitlines():
    m = re.match(r"([0-9a-f]+)-[0-9a-f]+ \S+ 0+ \S+ \d+\s+(/\S+\.so[^ ]*)$", l)
    if m and m.group(2) not in base: base[m.group(2)] = int(m.group(1), 16)
for pc, c in counts.items():
    for lo, hi, off, path in maps:
        if lo <= pc < hi:
            a = pc - base.get(path, lo - off)
            addrs, names = symtab(path)
            i = bisect.bisect_right(addrs, a) - 1
            fn[(os.path.basename(path), names[i] if i >= 0 else "?")] += c
            break
    else:
        fn[("(jit/other)", "")] += c
tot = sum(fn.values())
with open(out + ".hot", "w") as f:
    for (lib, n), c in fn.most_common():
        f.write(f"{c:10d} {100*c/tot:5.1f}% {lib} {n}\n")
sys.stdout.write(r.stdout)
