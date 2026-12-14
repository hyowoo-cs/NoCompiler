#!/usr/bin/env python3
"""llvm-mca estimate (NOT measured speed) of the executed path of the original and a candidate.
usage: path_mca.py FUNC CAND.s SCENARIO_C ARG [cpus...]
Builds a static AArch64 binary (zig cc, musl) with orig/FUNC.s, the candidate (renamed cand_FUNC) and
the scenario main, runs it once under qemu-aarch64-static -d exec,nochain, cuts the executed translation
blocks inside each function into one instruction trace (one call), and gives it to llvm-mca
(-iterations=1000: back-to-back calls, branches assumed predicted)."""
import os, re, subprocess, sys, tempfile
func, cand, scen, arg = sys.argv[1:5]
cpus = sys.argv[5:] or ["cortex-a78ae", "cortex-a76", "neoverse-n1"]
MCA = "/home/ec2-user/.local/opt/llvm23/llvm-mca"
here = os.path.dirname(os.path.abspath(__file__)) + "/.."
t = tempfile.mkdtemp()
src = open(cand).read()
open(f"{t}/cand.s", "w").write(re.sub(rf"\b{func}\b", f"cand_{func}", src))
subprocess.run(["zig", "cc", "-target", "aarch64-linux-musl", "-O2", "-static", scen, f"{here}/orig/{func}.s",
                f"{t}/cand.s", "-o", f"{t}/b"], check=True)
subprocess.run(["qemu-aarch64-static", "-one-insn-per-tb", "-d", "exec,nochain", "-D", f"{t}/log", f"{t}/b", arg])
syms = {}
for l in subprocess.run(["llvm-nm", "-S", f"{t}/b"], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 4 and p[3] in (func, f"cand_{func}"): syms[p[3]] = (int(p[0], 16), int(p[1], 16))
dis = {}
for name, (a, n) in syms.items():
    out = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={a}", f"--stop-address={a+n}",
                          f"{t}/b"], capture_output=True, text=True).stdout
    for l in out.splitlines():
        m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*([^<]*)", l)
        if m: dis[int(m.group(1), 16)] = (name, (m.group(2) + " " + m.group(3)).strip())
trace = {f: [] for f in syms}
for l in open(f"{t}/log"):
    m = re.search(r"\[[0-9a-f]+/([0-9a-f]+)/", l)
    if m:
        pc = int(m.group(1), 16)
        if pc in dis:
            name, ins = dis[pc]
            # branch targets as labels are irrelevant to llvm-mca: drop the operand list of branches
            if re.match(r"(b|bl|cbz|cbnz|tbz|tbnz|b\.\w+)\s", ins): ins = re.sub(r"0x[0-9a-f]+", ".", ins)
            trace[name].append(ins)
for name in (func, f"cand_{func}"):
    body = "\n".join(i.replace(" .", " 0") if i.split()[0].startswith(("b", "cb", "tb")) else i for i in trace[name]) + "\n"
    open(f"{t}/{name}.trace.s", "w").write(body)
    for c in cpus:
        out = subprocess.run([MCA, "-mtriple=aarch64", f"-mcpu={c}", "-iterations=1000", "-noalias=" + os.environ.get("MCA_NOALIAS", "true")], input=body,
                             capture_output=True, text=True)
        m = re.search(r"Total Cycles:\s+(\d+)", out.stdout)
        cyc = int(m.group(1)) / 1000 if m else float("nan")
        print(f"{name:28s} {c:13s} {len(trace[name]):3d} insns/call {cyc:7.2f} cycles/call (llvm-mca estimate, noalias=" + os.environ.get("MCA_NOALIAS", "true") + ")"
              + ("" if m else " ERR " + out.stderr[:200]))
print("traces in", t)
