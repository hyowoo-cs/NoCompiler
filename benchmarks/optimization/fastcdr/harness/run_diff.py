#!/usr/bin/env python3
"""Compare linked loop bytes: run_diff.py ORIGINAL.so PATCHED.so."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def loop_bytes(path, start, end):
    data = path.read_bytes()
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phentsize, phnum = struct.unpack_from("<HH", data, 54)
    for index in range(phnum):
        kind, flags, offset, address, _, size, _, _ = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + index * phentsize
        )
        if kind == 1 and flags & 1 and address <= start < end <= address + size:
            return data[offset + start - address : offset + end - address]
    raise ValueError(f"loop range outside executable segments in {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("patched", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        assembly = [".text"]
        for prefix, library in (("original", args.original), ("candidate", args.patched)):
            for suffix, start, end, setup in (
                ("i16", 0xBCA0, 0xBCD0, ["str x0, [x19, #152]", "add x2, x1, x2", "mov x3, x1"]),
                ("i32", 0x108CC, 0x10924, ["str x0, [x19, #152]", "add x2, x1, x2", "mov x20, x1"]),
                ("read_i16", 0xE22C, 0xE274, ["mov x4, x1", "add x2, x0, x2"]),
                ("read_i32", 0x10CE4, 0x10D3C, ["str x1, [x19, #152]", "add x2, x0, x2"]),
            ):
                name = f"{prefix}_{suffix}"
                blob = work / f"{name}.bin"
                blob.write_bytes(loop_bytes(library, start, end))
                assembly.extend([
                    f".global {name}",
                    f"{name}:",
                    "    stp x19, x20, [sp, #-176]!",
                    "    add x19, sp, #16",
                    *(f"    {instruction}" for instruction in setup),
                    f'    .incbin "{blob}"',
                    "    ldr x0, [x19, #152]",
                    "    ldp x19, x20, [sp], #176",
                    "    ret",
                ])
        source = work / "loops.s"
        source.write_text("\n".join(assembly) + "\n")
        harness = Path(__file__).with_name("swap_diff.c")
        binary = work / "diff"
        subprocess.run([
            "zig", "cc", "-target", "aarch64-linux-musl", "-static", "-O2",
            str(harness), str(source), "-o", str(binary),
        ], check=True)
        subprocess.run(["qemu-aarch64-static", str(binary)], check=True)


if __name__ == "__main__":
    main()
