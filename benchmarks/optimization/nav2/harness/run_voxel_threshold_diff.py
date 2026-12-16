#!/usr/bin/env python3
"""Compare marked-threshold decisions and indexed voxel stores in extracted Nav2 code."""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path


REGIONS = {
    "clear": ("0x28ac", "0x28d8", "0x290c", ["mov w8, w0", "mov w3, w1"]),
    "column": ("0x31dc", "0x3204", "0x32bc", ["mov w4, w1", "mov w1, w0"]),
    "column-marked": (
        "0x31dc", "0x3204", "0x32bc",
        ["mov w4, w1", "movk x4, #0xa5a5, lsl #48", "mov w1, w0"],
    ),
    "column-unknown": (
        "0x3204", "0x322c", None,
        ["mov w3, w1", "movk x3, #0xa5a5, lsl #48"],
    ),
    "state": ("0x2ff4", "0x3000", None, []),
    "state-onehot": ("0x2fdc", "0x3000", None, ["mov w3, w1"]),
    "mark": ("0x155f64", "0x155c08", "0x15619c", ["mov w3, w1", "mov w1, #1"]),
    "mark-indexed": (
        "0x155f48", "0x155c08", "0x15619c",
        ["sub x4, x3, w2, sxtw #2", "mov w3, w1", "mov w1, #1"],
    ),
}


def wrapper(path, name, region):
    start, below, above, inputs = REGIONS[region]
    end = "0x155f8c" if region in ("mark", "mark-indexed") else below
    disassembly = subprocess.check_output([
        "llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
        f"--stop-address={end}", path,
    ], text=True)
    lines = [".text", f".global {name}", f"{name}:", *inputs]
    for address, instruction in re.findall(r"^\s+([0-9a-f]+):\s+(\S.*?)\s*$", disassembly, re.M):
        lines.append(f".L{name}_{address}:")
        lines.append(re.sub(r"0x([0-9a-f]+) <[^>]*>", rf".L{name}_\1", instruction))
    lines.append(f".L{name}_{below[2:]}:")
    if above is None:
        lines.append("ret")
    else:
        lines.extend(["mov w0, #0", "ret", f".L{name}_{above[2:]}:", "mov w0, #1", "ret"])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original")
    parser.add_argument("candidate")
    parser.add_argument("--region", choices=REGIONS, default="clear")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        assembly = root / "threshold.s"
        assembly.write_text(wrapper(args.original, "original", args.region) + wrapper(args.candidate, "candidate", args.region))
        binary = root / "diff"
        source = {
            "mark-indexed": "mark_voxel_indexed_diff.c",
            "state-onehot": "voxel_state_onehot_diff.c",
        }.get(args.region, "voxel_threshold_diff.c")
        flags = ["-DTEST_WIDE_THRESHOLDS"] if args.region in ("column-marked", "column-unknown") else []
        subprocess.run([
            "zig", "cc", "-target", "aarch64-linux-musl", "-static", "-O2", *flags,
            str(Path(__file__).with_name(source)), str(assembly),
            "-o", str(binary),
        ], check=True)
        subprocess.run(["qemu-aarch64-static", str(binary)], check=True)


if __name__ == "__main__":
    main()
