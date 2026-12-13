#!/usr/bin/env bash
# Regenerates crates/nocompiler-ir/tests/data/neon_qemu.txt: each instruction of neon_qemu_ops.s run
# under qemu-aarch64-static on six 48-byte inputs (v0, v1, v2), the 16 bytes of v0 after it.
# Needs zig (aarch64-linux-musl), clang, llvm-objdump, qemu-aarch64-static.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export ZIG_GLOBAL_CACHE_DIR=$tmp/zc ZIG_LOCAL_CACHE_DIR=$tmp/zl
ops=$here/neon_qemu_ops.s
mapfile -t lines < <(grep -v '^\s*$' "$ops")
{
    echo '	.text'
    for k in "${!lines[@]}"; do
        printf '\t.globl f%d\nf%d:\n\tldr q0, [x0]\n\tldr q1, [x0, #16]\n\tldr q2, [x0, #32]\n\t%s\n\tstr q0, [x1]\n\tret\n' \
            "$k" "$k" "${lines[$k]}"
    done
} > "$tmp/ops.s"
n=${#lines[@]}
{
    echo '#include <stdio.h>'
    echo '#include <stdint.h>'
    for ((k = 0; k < n; k++)); do echo "void f$k(const uint8_t*, uint8_t*);"; done
    printf 'void (*fs[])(const uint8_t*, uint8_t*) = {'
    for ((k = 0; k < n; k++)); do printf 'f%d,' "$k"; done
    echo '};'
    cat <<C
static uint64_t st = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
int main(void) {
  uint8_t in[48], out[16];
  for (int set = 0; set < 6; set++) {
    for (int i = 0; i < 48; i++) in[i] = (uint8_t)rnd();
    if (set == 1) for (int i = 0; i < 48; i++) in[i] = (i % 2) ? 0x7f : 0xff;
    if (set == 2) for (int i = 0; i < 48; i++) in[i] = (i % 4 == 3) ? 0x80 : 0x00;
    if (set == 3) for (int i = 0; i < 48; i++) in[i] = (i % 2) ? 0x80 : ((i * 37) & 0xff);
    for (int k = 0; k < $n; k++) {
      fs[k](in, out);
      printf("%d ", k);
      for (int i = 0; i < 48; i++) printf("%02x", in[i]);
      printf(" ");
      for (int i = 0; i < 16; i++) printf("%02x", out[i]);
      printf("\n");
    }
  }
  return 0;
}
C
} > "$tmp/main.c"
zig cc -target aarch64-linux-musl -static -O1 "$tmp/main.c" "$tmp/ops.s" -o "$tmp/qd"
clang --target=aarch64-linux-gnu -c "$ops" -o "$tmp/enc.o"
mapfile -t words < <(llvm-objdump -d "$tmp/enc.o" | grep -E '^\s+[0-9a-f]+:' | awk '{print $2}')
out=$root/crates/nocompiler-ir/tests/data/neon_qemu.txt
{
    echo "# AArch64 SIMD lifts against QEMU ($(qemu-aarch64-static --version | head -1)): word, instruction,"
    echo '# the 48 input bytes (v0, v1, v2) and the 16 bytes of v0 after it.'
    echo '# Regenerate: benchmarks/optimization/opencv/scripts/neon_qemu.sh'
    qemu-aarch64-static "$tmp/qd" | while read -r k i o; do
        echo "${words[$k]} ${lines[$k]// /_} $i $o"
    done
} > "$out"
echo "wrote $out ($(grep -vc '^#' "$out") cases)"
