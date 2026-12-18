#!/bin/sh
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
    for op in min max; do
        case $op in
            min) start=0xb3f40 ;;
            max) start=0xb3edc ;;
        esac
        name=${side}_${op}
        python3 "$d/scripts/extract.py" "$library" "$start" 12 "${name}_body" > "$out/$name.s"
        cat >> "$out/$name.s" <<ASM
    ret
    .global $name
$name:
    stp x20, x30, [sp, #-16]!
    mov w20, w0
    mov w0, w1
    bl ${name}_body
    mov w0, w20
    ldp x20, x30, [sp], #16
    ret
ASM
    done
done
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/downsample_diff.c" \
    "$out"/*.s -o "$out/diff"
qemu-aarch64-static "$out/diff"
