#!/usr/bin/env bash
# Check whole-function replay of a patch, with the function ABI and loader held fixed.
set -euo pipefail
tool=${1:-${NOCOMPILER:-target/debug/nocompiler}}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
assemble() {
    local name=$1
    shift
    printf '%s\n' '.text' '.globl sample' '.type sample,%function' 'sample:' "$@" ret \
        '.size sample,.-sample' > "$tmp/$name.s"
    clang --target=aarch64-none-elf -c "$tmp/$name.s" -o "$tmp/$name.o"
    ld.lld -e sample "$tmp/$name.o" -o "$tmp/$name.elf"
}
assemble original 'mov x1,#0' 'add x2,x1,#2' 'add x0,x2,#3'
assemble valid 'mov x1,#0' 'mov x2,#2' 'add x0,x2,#3'
assemble changed 'mov x1,#0' 'mov x2,#4' 'add x0,x2,#3'
# Equal function results, but a second edit in the continuation.
assemble outside 'mov x1,#0' 'mov x2,#2' 'mov x0,#5'
# The proposed replacement assumes x1=0. This prefix sets it to 1.
assemble other 'mov x1,#1' 'add x2,x1,#2' 'add x0,x2,#3'
assemble unsound 'mov x1,#1' 'mov x2,#2' 'add x0,x2,#3'
addr=$(llvm-nm "$tmp/original.elf" | awk '$3 == "sample" { print "0x" $1 }')
test -n "$addr"
window="$((addr+4)):$((addr+8))"
pair() {
    local left=$1 right=$2
    shift 2
    "$tool" equiv prove "$tmp/$left.elf:$window" \
        "$tmp/$right.elf:$window" "$@"
}
pair original valid --scope function --in-place | jq -e '
    .status == "function-proved" and .scope == "function" and
    .entry_and_live_out_verified and .context.symbol == "sample" and
    .theorem == "RelCheck.contextual_equiv" and .observations.nzcv == "all" and
    .redistribution_verified == false and .total_function_equivalence == false' >/dev/null
for cases in 'other unsound' 'original changed' 'original outside'; do
    read -r left right <<< "$cases"
    rc=0
    pair "$left" "$right" --scope function > "$tmp/result" || rc=$?
    test "$rc" = 1
    jq -e '.verdict == "not-proved" and .entry_and_live_out_verified == false and
        (.error | contains("evaluated that the proposition"))' "$tmp/result" >/dev/null
done
# A local proof must remain local, even when its entire observation matches.
printf "exit 0x%x\n" "$((addr+8))" > "$tmp/slice.rel"
pair original original --full-observations --cert "$tmp/slice.rel" | jq -e '
    .status == "region-proved" and .scope == "region" and
    .entry_and_live_out_verified == false and .optimization_verified == false' >/dev/null
