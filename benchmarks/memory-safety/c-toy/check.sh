#!/bin/bash
# Checks the annotated trial files against the objects compiled from C, with the
# default rules and with --loops natural.
#   benchmarks/memory-safety/c-toy/check.sh [BUILD_DIR]
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
B=${1:-/mnt/scratch/$USER/typed-trial-build}
T=${NOCOMPILER_TYPED:-${CARGO_TARGET_DIR:-target}/release/nocompiler-typed}
for a in examples/typed/ann/*.ann; do
  f=$(basename "$a" .ann)
  echo "== $f (S2)"; "$T" check "examples/typed/$f.s" --object "$B/$f.o"
  echo "== $f (natural loops)"; "$T" check "examples/typed/$f.s" --object "$B/$f.o" --loops natural
done
# Run the programs that have a _start under qemu (a sanity check of the compiled code).
LLD=${LLD:-$(command -v ld.lld || command -v ld.lld-20 || true)}
QEMU=${QEMU_RISCV64:-$(command -v qemu-riscv64-static || command -v qemu-riscv64 || true)}
if [ -n "$LLD" ] && [ -n "$QEMU" ]; then
  "$LLD" -static -e _start -o "$B/hello.elf" "$B/hello.o"
  rc=0
  out=$("$QEMU" "$B/hello.elf") || rc=$?
  if [ "$out" != "nocompiler" ] || [ "$rc" -ne 0 ]; then
    echo "qemu hello: FAILED ($out, $rc)" >&2
    exit 1
  fi
  echo "qemu hello: ok"
  "$LLD" -static -e _start -o "$B/sum.elf" "$B/sum.o"
  rc=0
  "$QEMU" "$B/sum.elf" || rc=$?
  if [ "$rc" -ne 24 ]; then
    echo "qemu sum: FAILED ($rc)" >&2
    exit 1
  fi
  echo "qemu sum: ok (24)"
else
  echo "qemu run skipped: needs ld.lld and qemu-riscv64"
fi
