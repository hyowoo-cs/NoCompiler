#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 "$d/../nav2/scripts/extract.py" "$1" 0xa4af8 16 original_body > "$out/original.s"
cat >> "$out/original.s" <<'ASM'
    ret
ASM
cat > "$out/wrap.s" <<'ASM'
.text
.global orig_0xa4b08
orig_0xa4b08:
    ret
.macro wrap name body
.global \name
\name:
    str x30, [sp, #-16]!
    mov x13, x0
    mov x14, x1
    mov w15, w2
    movi v0.16b, #255
    bl \body
    ldr x30, [sp], #16
    ret
.endm
wrap original original_body
wrap candidate region
ASM
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/unpack_rgb_unroll_diff.c" \
    "$out"/*.s "$d/candidates/unpack_RGB_unroll.s" -o "$out/diff"
qemu-aarch64-static "$out/diff"
