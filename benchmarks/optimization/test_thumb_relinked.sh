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

# Check the same pinned contract against a type-safe arithmetic mutation.
# Uses the current replay's function, signature and certificate.
reject_arithmetic() {
    clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "$tmp/wrong.s" -o "$tmp/wrong.o"
    ld.lld -Ttext=0x40000 -e "$fn" "$tmp/wrong.o" -o "$tmp/wrong.elf"
    "${NOCOMPILER_TYPED:-$(dirname "$tool")/nocompiler-typed}" check "$tmp/wrong.s" \
        --image "$tmp/wrong.elf" --export-lean "$tmp/wrong.lean"
    local rc=0
    NOCOMPILER_ANNOTATIONS_SHA256="$signature" \
    NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/input.o" | cut -d' ' -f1) \
        "$tool" equiv prove "$tmp/input.o:$fn" "$tmp/wrong.o:$fn" \
        --annotations "$original,$tmp/wrong.s" --property refinement \
        --cert "$here/$cert.rel" > "$tmp/wrong.json" || rc=$?
    [[ $rc == 1 ]]
    jq -e --arg what "$1" --arg seg "$2" '.typed and .status == "unknown" and .first_failure.what == $what and
        .first_failure.seg == $seg and .optimization_verified == false' "$tmp/wrong.json"
}

replay() {
    local lib=$1 fn=$2 cert=$3 member address suffix proof
    if [[ $# == 5 ]]; then
        member=$4
        address=$5
    else
        member=$(jq -er --arg f "$fn" '[.regions[] | select(.function == $f)] |
        select(length == 1) | .[0].member' "$archive/$lib.json")
        address=$(jq -er --arg f "$fn" '.regions[] | select(.function == $f) | .firmware_start - .section_offset' "$archive/$lib.json")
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
    local theorem=RelCheck.placed_refinement ext
    local original candidate signature text
    case "$fn" in
        arm_dot_prod_q15)
            original="$here/cmsis-dsp/test/dot_original.s"
            candidate="$tmp/annotated.s"
            dot_candidate > "$candidate"
            signature=519fe648b0b9b5ab278ba1215c18450415975a114beb834bb745eb80dbcab58f
            text=0954e022d47066a27556d5fb8970980c4a005b482b9dbba5228785b705223c34 ;;
        arm_mult_q15)
            original="$here/cmsis-dsp/test/mult_original.s"
            candidate="$here/cmsis-dsp/test/mult_candidate.s"
            signature=69f1808c33b36f431569bb755d7e67af72eda51d597db59c74509fd59bb44f15
            text=e86691e265fe794ce7f3d12d948452afa8657e0dc51af82e3638566e33c5dc6c ;;
        arm_power_q15)
            original="$here/cmsis-dsp/test/power_original.s"
            candidate="$here/cmsis-dsp/test/power_candidate.s"
            signature=81942fdeb3210032696c97529188b7a098bce2c4ce69844ebe522bd9d288ee1b
            text=2dd325e0aa2ab37961cad4759ddf6ffd4dd031548e57d149d438f3a9bcdf1bbb ;;
        arm_s8_to_s16_unordered_with_offset)
            original="$here/cmsis-nn/cortex-m/test/s8_original.s"
            candidate="$here/cmsis-nn/cortex-m/test/s8_candidate.s"
            signature=fb731c632cf9f1a19fe7eea71b346936da54a29ce3ec16e115bc3a20160cc253
            text=518db9fcc7be11703eba1b9323a2f31fdebaea3d824faefde8fe72351ba2eca0 ;;
        *) return 1 ;;
    esac
    proof=$(mktemp -d "$(realpath "$archive")/$fn-proof.XXXXXXXX")
    NOCOMPILER_ANNOTATIONS_SHA256="$signature" \
    NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/input.o" | cut -d' ' -f1) \
    "$tool" equiv prove "$tmp/input.o:$fn" "$tmp/input-patched.o:$fn" \
        --keep "$proof" --annotations "$original,$candidate" --property refinement \
        --cert "$here/$cert.rel" > "$tmp/report.json" || {
            jq -c '.error // .first_failure // .status' "$tmp/report.json" >&2
            exit 1
        }
    jq -e --arg text "$text" --arg f "$fn" --arg t "$theorem" 'select(.status == "typed-code-proved" and
        .proof == "total-left" and .theorem == $t and .frame_condition_verified and
        .typed_image_binding.placement_verified and .typed_image_binding.artifact_bytes_verified and
        .typed_image_binding.left.function_sha256 == $text) |
        {function:$f,proof,theorem}' "$tmp/report.json"
    # Pin both files to the current successful theorem audit before import.
    for ext in lean olean; do
        local key=source_sha256
        if [[ $ext == olean ]]; then key=olean_sha256; fi
        local digest
        digest=$(jq -er --arg key "$key" --arg t "$theorem" '.audited_module | select(.theorem == $t and .axioms) | .[$key]' "$tmp/report.json")
        [[ $digest == "$(sha256sum "$proof/Stage2.$ext" | cut -d' ' -f1)" ]]
    done
    (
        export REUSE_MODULE="$proof/Stage2.olean" REUSE_DIGEST="$digest" REUSE_MEMBER="$member" REUSE_FUNCTION="$fn"
        local absolute
        absolute=$(realpath "$archive")
        cd "$root"
        local test=(cargo test --locked --release -p nocompiler-rel --test archive_reuse -- --ignored)
        REUSE_REPORT="$proof/link-object.json" REUSE_L="$tmp/input.o" REUSE_R="$tmp/input-patched.o" "${test[@]}"
        REUSE_REPORT="$proof/link-archive.json" REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
        # Different images can also occupy the same virtual addresses.
        export REUSE_ENTRY_R="$REUSE_ENTRY_L"
        ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" -e "$fn" "$absolute/lib$lib-patched.a" -o "$REUSE_ELF_R"
        REUSE_REPORT="$proof/link-in-place.json" REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
        # Bind the same text at the link-time addresses of ET_DYN images.
        # The theorem quantifies independently over both runtime load biases.
        ld.lld -shared -Ttext="$(printf '0x%x' "$REUSE_ENTRY_L")" -u "$fn" "$absolute/lib$lib.a" -o "$tmp/original.so"
        ld.lld -shared -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" "$absolute/lib$lib-patched.a" -o "$tmp/relinked.so"
        REUSE_ELF_L="$tmp/original.so" REUSE_ELF_R="$tmp/relinked.so" \
            REUSE_REPORT="$proof/link-shared.json" REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
    )
    if [[ $archive == "$tmp" ]]; then
        case "$fn" in
            arm_dot_prod_q15)
                sed '0,/smlald/s//smlalbb/' "$candidate" > "$tmp/wrong.s"
                reject_arithmetic "right register 12" "cut 0x10" ;;
            arm_mult_q15)
                sed 's/ssat r1, #16, r5, asr #15/ssat r1, #16, r5, asr #14/' "$candidate" > "$tmp/wrong.s"
                reject_arithmetic "right register 1" "cut 0x32" ;;
        esac
    else
        cp "$tmp/report.json" "$proof/report.json"
        printf 'Reused audited module in %s\n' "$proof"
    fi
}
# Rebuild the disassembled functions in CI. Pin the compiler output
# so a different baseline cannot accidentally exercise a different proof.
if [[ $archive == --dot-only || $archive == --fixtures ]]; then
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
    if [[ $1 == --fixtures ]]; then
        fixture() {
            local lib=$1 fn=$2 base=$3 cert=$4 suffix src
            for suffix in '' -patched; do
                src=${base}_original.s
                if [[ -n $suffix ]]; then src=${base}_candidate.s; fi
                clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "$here/$src" -o "$tmp/$fn.o"
                llvm-ar rcsD "$tmp/lib$lib$suffix.a" "$tmp/$fn.o"
            done
            replay "$lib" "$fn" "$cert" "$fn.o" 0x8001000
        }
        fixture cmsis-dsp arm_mult_q15 cmsis-dsp/test/mult cmsis-dsp/certs/mult_typed
        fixture cmsis-dsp arm_power_q15 cmsis-dsp/test/power cmsis-dsp/certs/power_typed
        fixture cmsis-nn arm_s8_to_s16_unordered_with_offset cmsis-nn/cortex-m/test/s8 \
            cmsis-nn/cortex-m/certs/s8_to_s16_unordered_with_offset
    fi
    exit 0
fi
replay cmsis-nn arm_s8_to_s16_unordered_with_offset cmsis-nn/cortex-m/certs/s8_to_s16_unordered_with_offset
replay cmsis-dsp arm_dot_prod_q15 cmsis-dsp/certs/dot_prod_q15
replay cmsis-dsp arm_power_q15 cmsis-dsp/certs/power_typed
replay cmsis-dsp arm_mult_q15 cmsis-dsp/certs/mult_typed
