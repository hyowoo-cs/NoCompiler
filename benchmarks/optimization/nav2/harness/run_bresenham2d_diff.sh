#!/bin/sh
# Compare the loop bytes from the original and patched liblayers.so.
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
    for axis in x y; do
        case $axis in
            x) start=0x122320 ;;
            y) start=0x122468 ;;
        esac
        name=${side}_${axis}
        python3 "$d/scripts/extract.py" "$library" "$start" 0x30 "${name}_body" > "$out/$name.s"
        cat >> "$out/$name.s" <<ASM
    ret
    .global $name
$name:
    ldr w9, [sp]
    stp x26, x30, [sp, #-16]!
    mov x26, x5
    bl ${name}_body
    ldp x26, x30, [sp], #16
    ret
ASM
    done
done
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/bresenham2d_diff.c" \
    "$out"/*.s -o "$out/diff"
qemu-aarch64-static "$out/diff"
