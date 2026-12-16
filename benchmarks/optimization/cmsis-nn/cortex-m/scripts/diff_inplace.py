#!/usr/bin/env python3
"""Run a freestanding Arm differential harness against two ELF text images.

Each FUNCTION=ALIAS pair exposes the actual linked symbol as ALIAS_o / ALIAS_c
to the harness. The original text layout and internal calls are retained.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def inspect_section(image, section):
    sections = subprocess.check_output(["llvm-objdump", "-h", image], text=True)
    for line in sections.splitlines():
        fields = line.split()
        if len(fields) >= 4 and fields[1] == section:
            return int(fields[3], 16), int(fields[2], 16)
    raise ValueError(f"{image} has no {section} section")


def assemble_text(image, bindings, suffix, work, arch):
    start, size = inspect_section(image, ".text")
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
    thumb = arch == "thumb"
    asm = [".syntax unified", ".thumb"] if thumb else []
    asm.extend([".text", ".balign 8"])
    cursor = 0
    for offset, name in labels:
        if not cursor <= offset < size:
            raise ValueError(f"{name} is outside .text in {image}")
        if offset != cursor:
            asm.append(f'.incbin "{binary}", {cursor}, {offset - cursor}')
        asm.append(f".global {name}")
        asm.append(".thumb_func" if thumb else f".type {name}, %function")
        asm.append(f"{name}:")
        cursor = offset
    asm.append(f'.incbin "{binary}", {cursor}, {size - cursor}')
    source = f"text{suffix}.s"
    obj = f"text{suffix}.o"
    (Path(work) / source).write_text("\n".join(asm) + "\n")
    target = ["--target=thumbv7em-none-eabihf", "-mcpu=cortex-m7"] if thumb else ["--target=aarch64-linux-gnu"]
    subprocess.run(
        ["clang", *target, "-c", source, "-o", obj],
        cwd=work,
        check=True,
    )
    return obj


def shared_rodata(original, candidate, work):
    address, size = inspect_section(original, ".rodata")
    if inspect_section(candidate, ".rodata") != (address, size):
        raise ValueError("firmware .rodata addresses and sizes differ")
    for image, name in [(original, "original"), (candidate, "candidate")]:
        subprocess.run(
            ["llvm-objcopy", "--dump-section", f".rodata={name}.bin", image, f"{name}.elf"],
            cwd=work,
            check=True,
        )
    if (Path(work) / "original.bin").read_bytes() != (Path(work) / "candidate.bin").read_bytes():
        raise ValueError("firmware .rodata bytes differ")
    source = Path(work) / "rodata.s"
    source.write_text('.section .firmware_rodata,"a",%progbits\n.incbin "original.bin"\n')
    return ["-Wl,--section-start=.firmware_rodata=" + hex(address), source]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("harness", type=Path)
    parser.add_argument("symbols", metavar="FUNCTION=ALIAS", nargs="+")
    parser.add_argument("--arch", choices=["thumb", "aarch64"], default="thumb")
    parser.add_argument("--shared-rodata", action="store_true",
                        help="map the identical .rodata sections at their original address")
    args = parser.parse_args()
    bindings = [item.split("=", 1) for item in args.symbols]
    with tempfile.TemporaryDirectory() as work:
        original = assemble_text(args.original.resolve(), bindings, "_o", work, args.arch)
        candidate = assemble_text(args.candidate.resolve(), bindings, "_c", work, args.arch)
        target = (["--target=armv7a-linux-gnueabihf", "-mthumb"] if args.arch == "thumb"
                  else ["--target=aarch64-linux-gnu"])
        qemu = (["qemu-arm", "-cpu", "cortex-a15"] if args.arch == "thumb" else
                [shutil.which("qemu-aarch64") or "qemu-aarch64-static", "-cpu", "max"])
        data = shared_rodata(args.original.resolve(), args.candidate.resolve(), work) if args.shared_rodata else []
        subprocess.run(
            [
                "clang", *target, "-ffreestanding",
                "-nostdlib", "-static", "-fuse-ld=lld", "-fomit-frame-pointer",
                args.harness.resolve(), original, candidate, *data, "-o", "diff",
            ],
            cwd=work,
            check=True,
        )
        subprocess.run([*qemu, "./diff"], cwd=work, check=True)


if __name__ == "__main__":
    main()
