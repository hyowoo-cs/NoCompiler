#!/usr/bin/env bash
# Check the existing framed certificates on two concrete links of each member.
set -euo pipefail
archive=${1:?supply the output directory of build_thumb_archives.sh}
tool=${NOCOMPILER:-nocompiler}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tmp=$(mktemp -d)
tmp=$(realpath "$tmp")
trap 'rm -rf "$tmp"' EXIT

replay() {
    local lib=$1 fn=$2 cert=$3 member address suffix proof
    if [[ $# == 5 ]]; then
        member=$4
        address=$5
    else
        member=$(jq -er --arg f "$fn" '[.regions[] | select(.function == $f and .scope == "whole-function")] |
        select(length == 1) | .[0].member' "$archive/$lib.json")
        address=$(jq -er --arg f "$fn" '.regions[] | select(.function == $f and .scope == "whole-function") | .firmware_start' "$archive/$lib.json")
    fi
    for suffix in '' -patched; do
        llvm-ar p "$archive/lib$lib$suffix.a" "$member" > "$tmp/input$suffix.o"
    done
    # Reuse the compiled proof on different left and right link layouts.
    export REUSE_ENTRY_L=$((address)) REUSE_ENTRY_R=$((address + 65536))
    export REUSE_ELF_L="$tmp/original.elf" REUSE_ELF_R="$tmp/relinked.elf"
    ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_L")" -e "$fn" "$tmp/input.o" -o "$REUSE_ELF_L"
    ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -e "$fn" "$tmp/input-patched.o" -o "$REUSE_ELF_R"
    printf -v address "0x%x" "$address"
    for address in "$address" 0x40000; do
        for suffix in '' -patched; do
            ld.lld -Ttext="$address" -e "$fn" "$tmp/input$suffix.o" -o "$tmp/out$suffix.elf"
        done
        proof="$tmp/$fn-$address"
        "$tool" equiv prove "$tmp/out.elf:$fn" "$tmp/out-patched.elf:$fn" \
            --keep "$proof" --in-place --cert "$here/$cert.rel" > "$tmp/report.json" || {
                jq -c '.error // .status' "$tmp/report.json" >&2
                exit 1
            }
        jq -e --arg f "$fn" --arg addr "$address" 'select(.status == "proved" and .level == "L2") |
            {function:$f,address:$addr,status}' "$tmp/report.json"
    done

    # Compile the certificate once for the last link. Each importer checks
    # the file but uses the very same RelCheck.partial_equiv constant.
    (cd "$root/lean" && lake lean "$proof/Stage2.lean" -- --root="$proof" -o "$proof/Stage2.olean") > "$tmp/build.log" 2>&1 || {
        tail -20 "$tmp/build.log" >&2
        exit 1
    }
    (
        export LEAN_PATH="$proof" REUSE_MEMBER="$member" REUSE_FUNCTION="$fn"
        REUSE_FRAME=$(awk '$1 == "frame" {print $2}' "$here/$cert.rel")
        export REUSE_FRAME
        local absolute
        absolute=$(realpath "$archive")
        cd "$root"
        local test=(cargo test --locked --release -p nocompiler-rel --test archive_reuse -- --ignored)
        REUSE_L="$tmp/input.o" REUSE_R="$tmp/input-patched.o" "${test[@]}"
        REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
    )
}
# Rebuild just the CMSIS-DSP dot product in CI. Pin the compiler output
# so a different baseline cannot accidentally exercise a different proof.
if [[ $archive == --dot-only ]]; then
    archive=$tmp
    fn=arm_dot_prod_q15
    sed -e "s/dot_prod_q15_candidate/$fn/g" -e '/^\.size/i\    .rept 7\n    udf #0\n    .endr' \
        "$here/cmsis-dsp/candidates/dot_prod_q15.s" > "$tmp/patched.s"
    for suffix in '' -patched; do
        src="$here/cmsis-dsp/test/dot_original.s"
        if [[ -n $suffix ]]; then src="$tmp/patched.s"; fi
        clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "$src" -o "$tmp/$fn.o"
        if [[ -z $suffix ]]; then
            llvm-objcopy -O binary --only-section=.text "$tmp/$fn.o" "$tmp/original.bin"
            echo "0954e022d47066a27556d5fb8970980c4a005b482b9dbba5228785b705223c34  $tmp/original.bin" | sha256sum -c -
        fi
        llvm-ar rcsD "$tmp/libcmsis-dsp$suffix.a" "$tmp/$fn.o"
    done
    replay cmsis-dsp "$fn" cmsis-dsp/certs/dot_prod_q15 "$fn.o" 0x8000878
    exit 0
fi
replay cmsis-nn arm_s8_to_s16_unordered_with_offset cmsis-nn/cortex-m/certs/s8_to_s16_unordered_with_offset
replay cmsis-dsp arm_dot_prod_q15 cmsis-dsp/certs/dot_prod_q15
replay cmsis-dsp arm_power_q15 cmsis-dsp/certs/power_q15_filters_power
