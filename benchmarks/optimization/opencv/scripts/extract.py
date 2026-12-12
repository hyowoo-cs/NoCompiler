#!/usr/bin/env python3
"""Extract a function from a linked AArch64 ELF as re-assemblable assembly.

    extract.py LIB.so START END NAME > NAME.s

Branch targets inside [START, END) become local labels (.L<offset>); the text is checked by
re-assembling (see check_bytes.sh). Used for the original kernels of the OpenCV benchmark.
"""
import re
import subprocess
import sys

lib, start, end, name = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0), sys.argv[4]
out = subprocess.run(
    ["llvm-objdump", "-d", "--no-show-raw-insn", "--no-leading-addr", "--print-imm-hex",
     f"--start-address={start:#x}", f"--stop-address={end:#x}", lib],
    check=True, capture_output=True, text=True).stdout
raw = subprocess.run(
    ["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start:#x}",
     f"--stop-address={end:#x}", lib], check=True, capture_output=True, text=True).stdout
insns = []
for line in raw.splitlines():
    m = re.match(r"\s+([0-9a-f]+):\s+(\S.*)$", line)
    if m:
        insns.append((int(m.group(1), 16), m.group(2).split("//")[0].rstrip()))
targets = set()
br = re.compile(r"^(b(?:\.\w+)?|bl|cbn?z|tbn?z)\s+(.*?)(0x[0-9a-f]+)(?:\s*<.*>)?$")
for addr, text in insns:
    m = br.match(text)
    if m and start <= int(m.group(3), 16) < end:
        targets.add(int(m.group(3), 16))
print(f"\t.text\n\t.globl\t{name}\n\t.p2align\t2\n\t.type\t{name},@function\n{name}:")
for addr, text in insns:
    if addr in targets:
        print(f".L{addr - start:x}:")
    m = br.match(text)
    if m:
        t = int(m.group(3), 16)
        if not start <= t < end:
            sys.exit(f"branch out of the function at {addr:#x}: {text}")
        text = f"{m.group(1)}\t{m.group(2)}.L{t - start:x}"
    text = re.sub(r"\s*<.*>$", "", text)
    print(f"\t{text}\t// {addr - start:x}")
print(f"\t.size\t{name}, .-{name}")
