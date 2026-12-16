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
    python3 "$d/scripts/extract.py" "$library" 0xe05a8 16 "${name}_body" > "$out/$name.s"
    cat >> "$out/$name.s" <<ASM
    ret
    .global $name
$name:
    stp x21, x28, [sp, #-32]!
    str x30, [sp, #16]
    mov w21, w3
    mov x28, x2
    mov w2, w1
    bl ${name}_body
    ldr x30, [sp, #16]
    ldp x21, x28, [sp], #32
    ret
ASM
done
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/inflation_store_diff.c" \
    "$out"/*.s -o "$out/diff"
qemu-aarch64-static "$out/diff"
