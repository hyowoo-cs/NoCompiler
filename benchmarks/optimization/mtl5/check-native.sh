#!/usr/bin/env bash
# Exercise the proof gate on copies of one proved pair, without changing WORK.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
tmp=$(mktemp -d "$WORK/test-native.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
variant=cortex_a78ae
symbol=mtl5_quad_i8i32
src=$WORK/$variant
dst=$tmp/$variant
mkdir "$dst"
cp "$src/quad.so" "$src/$symbol.so" "$src/$symbol.prove."{status,log} "$dst/"
export WORK=$tmp SYMBOLS=$symbol RUNS=1
./native.sh > "$tmp/positive.log"
grep -q '4000 cases, 0 differ' "$tmp/positive.log"

reject() {
    if ./native.sh > "$tmp/output" 2>&1 || ! grep -q 'missing, failed or mismatched proof' "$tmp/output"; then
        cat "$tmp/output" >&2
        echo "expected rejection for $1" >&2
        exit 1
    fi
    echo "$1 rejected"
}
echo 1 > "$dst/$symbol.prove.status"
reject 'failed SIMD replay'
cp "$src/$symbol.prove.status" "$dst/"
sed 's/"status":"proved"/"status":"unknown"/g' "$src/$symbol.prove.log" > "$dst/$symbol.prove.log"
reject 'unproved report'
sed "s/:$symbol/:other_kernel/g" "$src/$symbol.prove.log" > "$dst/$symbol.prove.log"
reject 'wrong symbol'
cp "$src/$symbol.prove.log" "$dst/"
for file in quad.so "$symbol.so"; do
    printf '\0' >> "$dst/$file"
    reject "changed $file"
    cp "$src/$file" "$dst/"
done
