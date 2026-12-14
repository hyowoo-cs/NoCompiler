#!/usr/bin/env python3
"""llvm-mca estimate (NOT measured speed) of the loop body between two labels of a .s file.
usage: mca.py FILE.s START_LABEL END_LABEL_EXCLUSIVE [cpus...]"""
import re, subprocess, sys
f, a, b = sys.argv[1:4]
cpus = sys.argv[4:] or ["cortex-a78ae", "cortex-a76", "neoverse-n1"]
MCA = "/home/ec2-user/.local/opt/llvm23/llvm-mca"
lines, on = [], False
for l in open(f):
    s = l.split("//")[0].strip()
    if s == a + ":": on = True; continue
    if s == b + ":": break
    if on and s and not s.startswith(".") and not s.endswith(":"):
        lines.append(s)
body = "\n".join(lines) + "\n"
for c in cpus:
    out = subprocess.run([MCA, "-mtriple=aarch64", f"-mcpu={c}", "-iterations=1000"], input=body, capture_output=True, text=True).stdout
    cyc = int(re.search(r"Total Cycles:\s+(\d+)", out).group(1))
    print(f"{c:14s} {len(lines):3d} insns/iter  {cyc/1000:6.2f} cycles/iter (llvm-mca estimate)")
    rt = re.search(r"Block RThroughput:\s+([\d.]+)", out).group(1)
    print(f"{'':14s} resource bound {rt} cycles/iter (llvm-mca Block RThroughput)")
