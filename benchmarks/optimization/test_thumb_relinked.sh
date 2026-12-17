#!/usr/bin/env bash
# Transport each framed proof to independently linked images.
set -euo pipefail
archive=${1:?supply the output directory of build_thumb_archives.sh}
tool=${NOCOMPILER:-nocompiler}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tmp=$(mktemp -d)
tmp=$(realpath "$tmp")
trap 'rm -rf "$tmp"' EXIT

dot_candidate() {
    awk '/^\.size/ {for (i=0; i<7; ++i) print "    udf #0"}
         {gsub(/dot_prod_q15_candidate/, "arm_dot_prod_q15"); print}' \
        "$here/cmsis-dsp/candidates/dot_prod_q15.s"
}

reject_dot() {
    local rc=0
    sed "$1" "$tmp/patched.s" > "$tmp/broken.s"
    "${NOCOMPILER_TYPED:-$(dirname "$tool")/nocompiler-typed}" check "$tmp/broken.s" > "$tmp/reason" 2>&1 || rc=$?
    [[ $rc == 1 ]]
    grep -Fq "$2" "$tmp/reason"
}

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
    ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_L")" -u "$fn" -e "$fn" "$archive/lib$lib.a" -o "$REUSE_ELF_L"
    ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" -e "$fn" "$archive/lib$lib-patched.a" -o "$REUSE_ELF_R"
    # One certificate proof. Import its audited module at both deployments.
    local theorem receipt
    local REUSE_TYPED ext
    if [[ $fn == arm_dot_prod_q15 ]]; then
        # The approved contract and machine code must both match the baseline.
        local original="$here/cmsis-dsp/test/dot_original.s"
        local candidate="$tmp/annotated.s"
        dot_candidate > "$candidate"
        proof=$(mktemp -d "$(realpath "$archive")/$fn-proof.XXXXXXXX")
        export REUSE_TYPED=1
        theorem=RelCheck.placed_refinement
        NOCOMPILER_ANNOTATIONS_SHA256=519fe648b0b9b5ab278ba1215c18450415975a114beb834bb745eb80dbcab58f \
        NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/input.o" | cut -d' ' -f1) \
        "$tool" equiv prove "$tmp/input.o:$fn" "$tmp/input-patched.o:$fn" \
            --keep "$proof" --annotations "$original,$candidate" --property refinement \
            --cert "$here/$cert.rel" > "$tmp/report.json" || {
                jq -c '.error // .first_failure // .status' "$tmp/report.json" >&2
                exit 1
            }
        jq -e --arg f "$fn" --arg t "$theorem" 'select(.status == "typed-code-proved" and
            .proof == "total-left" and .theorem == $t and .frame_condition_verified and
            .typed_image_binding.placement_verified and .typed_image_binding.artifact_bytes_verified and
            .typed_image_binding.left.function_sha256 == "0954e022d47066a27556d5fb8970980c4a005b482b9dbba5228785b705223c34") |
            {function:$f,proof,theorem}' "$tmp/report.json"
        receipt=.audited_module
    else
        unset REUSE_TYPED
        theorem=RelCheck.partial_equiv
        receipt=.level1.audited_module
        address=0x40000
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
    fi
    # Pin both files to the current successful theorem audit before import.
    for ext in lean olean; do
        local key=source_sha256
        if [[ $ext == olean ]]; then key=olean_sha256; fi
        local digest
        digest=$(jq -er --arg key "$key" --arg t "$theorem" "$receipt"' | select(.theorem == $t and .axioms) | .[$key]' "$tmp/report.json")
        [[ $digest == "$(sha256sum "$proof/Stage2.$ext" | cut -d' ' -f1)" ]]
    done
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
        # Different images can also occupy the same virtual addresses.
        export REUSE_ENTRY_R="$REUSE_ENTRY_L"
        ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" -e "$fn" "$absolute/lib$lib-patched.a" -o "$REUSE_ELF_R"
        REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
    )
    if [[ -n ${REUSE_TYPED:-} && $archive != "$tmp" ]]; then
        cp "$tmp/report.json" "$proof/report.json"
        printf 'Reused audited module in %s\n' "$proof"
    fi
}
# Rebuild just the CMSIS-DSP dot product in CI. Pin the compiler output
# so a different baseline cannot accidentally exercise a different proof.
if [[ $archive == --dot-only ]]; then
    archive=$tmp
    fn=arm_dot_prod_q15
    dot_candidate > "$tmp/patched.s"
    reject_dot 's/subs r4, #1/subs r4, #0/' '[loop-inv]'
    reject_dot 's/pop {r4, r5, r6, pc}/bx lr/' 'lr does not hold the return address'
    reject_dot '/pop/i\    str r3, [sp, #12]' 'popped pc does not hold the return address'
    reject_dot '/pop/i\    str r3, [sp]' 'r4 does not hold its entry value'
    reject_dot 's/    pop .*/    b .Lpad/;0,/    udf #0/s//.Lpad:\n    udf #0/' '[profile]'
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
