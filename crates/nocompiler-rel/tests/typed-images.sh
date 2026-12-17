#!/usr/bin/env bash
# The same annotation pair, checker and contract across four containers.
set -euo pipefail
tool=${1:-target/release/nocompiler}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

typed_pair() {
    local arch=$1 fn=$2 l=$3 r=$4 kind=$5
    shift 5
    local tag src ext
    for tag in left right; do
        src=$l
        if [[ $tag == right ]]; then src=$r; fi
        local flags=()
        if [[ $arch == riscv64 ]]; then flags=(-march=rv64g -mno-relax); fi
        clang --target="$arch-none-elf" "${flags[@]}" -c "$src" -o "$tmp/$tag.o"
        llvm-ar rcsD "$tmp/$tag.a" "$tmp/$tag.o"
        ld.lld -shared "$tmp/$tag.o" -o "$tmp/$tag.so"
        ld.lld -e "$fn" "$tmp/$tag.o" -o "$tmp/$tag.elf"
    done
    for ext in o a elf so; do
        "$tool" equiv prove "$tmp/left.$ext:$fn" "$tmp/right.$ext:$fn" \
            --require-typed="$l,$r" "$@" > "$tmp/$ext.json"
        jq -e --arg kind "$kind" '.status == "typed-source-proved" and
            .proof == $kind and .typed_image_binding.status == "tool-checked" and
            .typed_image_binding.placement_verified == false and
            .redistribution_verified == false and .optimization_verified == false' "$tmp/$ext.json"
    done
    jq -se 'map([.typed_image_binding.left.function_sha256,
        .typed_image_binding.right.function_sha256, .proof, .fp_spec]) | unique | length == 1' "$tmp/"*.json
}

ex=examples/equivalence
typed_pair riscv64 sum "$ex/sum.s" "$ex/sum.s" total --strategy path
typed_pair aarch64 sum "$ex/a64/sum.s" "$ex/a64/sum_idx.s" total-left --strategy path
# Swap the source but retain the candidate archive.
rc=0
"$tool" equiv prove "$tmp/left.o:sum" "$tmp/right.a:sum" \
    --require-typed="$ex/a64/sum.s,$ex/a64/sum.s" > "$tmp/mismatch" || rc=$?
[[ $rc != 0 ]]
jq -e '(.error | contains("typed function bytes")) and .verdict != "accept"' "$tmp/mismatch"
typed_pair aarch64 dotf "$ex/a64/fp_typed_c.s" "$ex/a64/fp_typed_r.s" approx-total --approx 1e-2 --outs ""
