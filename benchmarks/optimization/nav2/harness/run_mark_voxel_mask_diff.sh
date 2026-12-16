#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
original=$1
candidate=$2
for name in original candidate; do
    case $name in
        original) library=$original ;;
        candidate) library=$candidate ;;
    esac
    python3 "$d/scripts/extract.py" "$library" 0x155f48 12 "${name}_body" > "$out/$name.s"
    cat >> "$out/$name.s" <<ASM
    ret
    .global $name
$name:
    str x30, [sp, #-16]!
    mov w2, w1
    mov w1, #1
    bl ${name}_body
    orr x0, x0, x2, lsl #32
    ldr x30, [sp], #16
    ret
ASM
done
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/mark_voxel_mask_diff.c" \
    "$out"/*.s -o "$out/diff"
qemu-aarch64-static "$out/diff"
