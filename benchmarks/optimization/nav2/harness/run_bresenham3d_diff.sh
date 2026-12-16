#!/bin/sh
# Compare the minor-axis step extracted from the original and patched libvoxel_grid.so.
set -eu
d=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
original=$1
candidate=$2
for side in original candidate; do
    case $side in
        original) library=$original ;;
        candidate) library=$candidate ;;
    esac
    python3 "$d/scripts/extract.py" "$library" 0x2934 0x18 "${side}_body" > "$out/$side.s"
    cat >> "$out/$side.s" <<ASM
    mov w0, w17
    orr x0, x0, x23, lsl #32
    ret
    .global $side
$side:
    stp x21, x23, [sp, #-16]!
    stp xzr, x30, [sp, #-16]!
    mov w10, w1
    mov w15, w2
    mov w17, w3
    bl ${side}_body
    ldp xzr, x30, [sp], #16
    ldp x21, x23, [sp], #16
    ret
ASM
done
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/bresenham3d_diff.c" \
    "$out"/*.s -o "$out/diff"
qemu-aarch64-static "$out/diff"
