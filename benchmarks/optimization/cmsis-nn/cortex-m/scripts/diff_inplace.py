#!/usr/bin/env python3
"""Run a freestanding Thumb differential harness against two firmware text images.

Each FUNCTION=ALIAS pair exposes the actual linked symbol as ALIAS_o / ALIAS_c
to the harness. The original text layout and internal calls are retained.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile


def inspect_text(image):
    sections = subprocess.check_output(["llvm-objdump", "-h", image], text=True)
    for line in sections.splitlines():
        fields = line.split()
        if len(fields) >= 4 and fields[1] == ".text":
            return int(fields[3], 16), int(fields[2], 16)
    raise ValueError(f"{image} has no .text section")


def assemble_text(image, bindings, suffix, work):
    start, size = inspect_text(image)
    symbols = {}
    table = subprocess.check_output(["llvm-nm", "--defined-only", image], text=True)
    for line in table.splitlines():
        fields = line.split()
        if len(fields) == 3:
            symbols[fields[2]] = int(fields[0], 16) & ~1
    labels = sorted((symbols[fn] - start, alias + suffix) for fn, alias in bindings)
    binary = f"text{suffix}.bin"
    subprocess.run(
        ["llvm-objcopy", "-O", "binary", "--only-section=.text", image, binary],
        cwd=work,
        check=True,
    )
    asm = [".syntax unified", ".thumb", ".text", ".balign 8"]
    cursor = 0
    for offset, name in labels:
        if not cursor <= offset < size:
            raise ValueError(f"{name} is outside .text in {image}")
        if offset != cursor:
            asm.append(f'.incbin "{binary}", {cursor}, {offset - cursor}')
        asm.extend([f".global {name}", ".thumb_func", f"{name}:"])
        cursor = offset
    asm.append(f'.incbin "{binary}", {cursor}, {size - cursor}')
    source = f"text{suffix}.s"
    obj = f"text{suffix}.o"
    (Path(work) / source).write_text("\n".join(asm) + "\n")
    subprocess.run(
        ["clang", "--target=thumbv7em-none-eabihf", "-mcpu=cortex-m7", "-c", source, "-o", obj],
        cwd=work,
        check=True,
    )
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("harness", type=Path)
    parser.add_argument("symbols", metavar="FUNCTION=ALIAS", nargs="+")
    args = parser.parse_args()
    bindings = [item.split("=", 1) for item in args.symbols]
    with tempfile.TemporaryDirectory() as work:
        original = assemble_text(args.original.resolve(), bindings, "_o", work)
        candidate = assemble_text(args.candidate.resolve(), bindings, "_c", work)
        subprocess.run(
            [
                "clang", "--target=armv7a-linux-gnueabihf", "-mthumb", "-ffreestanding",
                "-nostdlib", "-static", "-fuse-ld=lld", "-fomit-frame-pointer",
                args.harness.resolve(), original, candidate, "-o", "diff",
            ],
            cwd=work,
            check=True,
        )
        subprocess.run(["qemu-arm", "-cpu", "cortex-a15", "./diff"], cwd=work, check=True)


if __name__ == "__main__":
    main()
