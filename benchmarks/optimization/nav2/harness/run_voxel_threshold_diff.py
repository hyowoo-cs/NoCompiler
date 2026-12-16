#!/usr/bin/env python3
"""Run the two branch exits of the z-major clear action's marked threshold."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def wrapper(path, name):
    disassembly = subprocess.check_output([
        "llvm-objdump", "-d", "--no-show-raw-insn", "--start-address=0x28ac",
        "--stop-address=0x28d8", path,
    ], text=True)
    lines = [".text", f".global {name}", f"{name}:", "mov w8, w0", "mov w3, w1"]
    for address, instruction in re.findall(r"^\s+([0-9a-f]+):\s+(\S.*?)\s*$", disassembly, re.M):
        lines.append(f".L{name}_{address}:")
        lines.append(re.sub(r"0x([0-9a-f]+) <[^>]*>", rf".L{name}_\1", instruction))
    lines.extend([f".L{name}_28d8:", "mov w0, #0", "ret",
                  f".L{name}_290c:", "mov w0, #1", "ret"])
    return "\n".join(lines) + "\n"


def main():
    original, candidate = sys.argv[1:]
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        assembly = root / "threshold.s"
        assembly.write_text(wrapper(original, "original") + wrapper(candidate, "candidate"))
        binary = root / "diff"
        subprocess.run([
            "zig", "cc", "-target", "aarch64-linux-musl", "-static", "-O2",
            str(Path(__file__).with_name("voxel_threshold_diff.c")), str(assembly),
            "-o", str(binary),
        ], check=True)
        subprocess.run(["qemu-aarch64-static", str(binary)], check=True)


if __name__ == "__main__":
    main()
