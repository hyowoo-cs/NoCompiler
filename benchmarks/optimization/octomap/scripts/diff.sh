#!/bin/bash
# diff.sh FUNC CAND.s [iters]: build harness/diff_<FUNC>.c (isNodeCollapsible: diff_collapsible.c) with orig/FUNC.s
# and the candidate (symbols renamed to cand_*), static AArch64 (zig cc, musl), run under qemu-aarch64-static.
set -euo pipefail
cd "$(dirname "$0")/.."
f=$1; c=$2; t=$(mktemp -d)
sed -E "s/\b($f(_[a-z]+)?)\b/cand_\1/g" "$c" > $t/cand.s
h=$(case $f in isNodeCollapsible) echo harness/diff_collapsible.c;; *) echo harness/diff_$f.c;; esac)
zig cc -target aarch64-linux-musl -O2 -static $h orig/$f.s $t/cand.s -o $t/diff -lm
qemu-aarch64-static $t/diff ${3:-200000}
rm -rf $t
