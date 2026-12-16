#!/usr/bin/env bash
# Usage: prove_all.sh OUT_DIR [--radix2] [--spectrum] [--sqrt] [--filterbank-sqrt] [--scale] [--log] [--spectral] [--maxabs] [--pcan] [--accumulate] [--log-archive] [additional equiv prove options]
set -euo pipefail
out=$1
shift
here=$(cd "$(dirname "$0")" && pwd)
patch="$here/../../cmsis-nn/cortex-m/scripts/patch_inplace.py"
orig="$out/tflm-proved.elf"
cand="$out/tflm-proved-candidate.elf"
window=_ZN11tflm_signal11ApplyWindowEPKsS1_iiPs
a=0x80001a0:0x80001bc
b=0x8000474:0x800049c
c=0x80004de:0x800052c

patches=(
    "$window+0x38:28=$here/candidates/apply_window_first_schedule.s"
    "kf_work+0x204:40=$here/candidates/kf_bfly4_schedule_204.s"
    "kf_work+0x26e:78=$here/candidates/kf_bfly4_schedule_26e.s"
)
ranges="$a,$b,$c"
outputs=()
lemmas=()
extra_bindings=
if [[ ${1:-} == --radix2 ]]; then
    shift
    cand="$out/tflm-all-butterflies-candidate.elf"
    d=0x8000f52:0x8000fb0
    patches+=("kf_work+0xce2:94=$here/candidates/kf_bfly2_packed_disjoint.s")
    sed -e 's/0x8000d48/0x8000fb0/' -e 's/0x8000e80/0x80010e8/' \
        "$here/certs/kf_bfly2_packed_disjoint.rel" > "$out/kf_bfly2.rel"
    ranges+=",$d"
    extra_bindings=",$d=$out/kf_bfly2.rel"
    outputs=(--outs "$d=r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 r14")
fi

if [[ ${1:-} == --spectrum ]]; then
    shift
    cand="$out/tflm-all-proved-candidate.elf"
    energy=_ZN6tflite11tflm_signal16SpectrumToEnergyEPK7ComplexIsEiiiPj
    e=0x8000122:0x8000142
    patches+=("$energy+0x11a:32=$here/candidates/spectrum_to_energy_last_pair.s")
    ranges+=",$e"
    extra_bindings+=",$e=$here/certs/spectrum_to_energy_last_pair.rel"
    live="$e=r0 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r14"
    if [[ ${#outputs[@]} -eq 0 ]]; then
        outputs=(--outs "$live")
    else
        outputs[1]+=",$live"
    fi
    lemmas=(--lemmas "$e=$here/certs/spectrum_to_energy_last_pair.lem")
fi

if [[ ${1:-} == --sqrt ]]; then
    shift
    cand="$out/tflm-all-proved-with-sqrt.elf"
    sqrt=_ZN6tflite11tflm_signal6Sqrt32Ej
    f=0x8001370:0x80013c4
    patches+=("$sqrt+0x50:84=$here/candidates/sqrt32_loop_it.s")
    ranges+=",$f"
    extra_bindings+=",$f=$out/sqrt32_loop_it.rel"
    sed -e 's/0x8000058/0x8001370/g' -e 's/0x80000ac/0x80013c4/g' \
        -e 's/0x8000076/0x800138e/g' -e 's/0x8000074/0x800138c/g' \
        -e 's/0x800008a/0x80013a2/g' -e 's/0x8000086/0x800139e/g' \
        -e 's/0x80000a2/0x80013ba/g' -e 's/0x800009c/0x80013b4/g' \
        "$here/certs/sqrt32_loop_it.rel" > "$out/sqrt32_loop_it.rel"
fi

if [[ ${1:-} == --filterbank-sqrt ]]; then
    shift
    cand="$out/tflm-all-proved-with-filterbank.elf"
    filterbank=_ZN6tflite11tflm_signal14FilterbankSqrtEPKyiiPj
    g=0x8001468:0x800146e
    patches+=("$filterbank+0x18:6=$here/candidates/filterbank_sqrt_ldrd.s")
    ranges+=",$g"
    extra_bindings+=",$g=$out/filterbank_sqrt_ldrd.rel"
    sed 's/0x80004be/0x800146e/' "$here/certs/filterbank_sqrt_ldrd.rel" > "$out/filterbank_sqrt_ldrd.rel"
fi

if [[ ${1:-} == --scale ]]; then
    shift
    cand="$out/tflm-all-proved-with-scale.elf"
    scale=_ZN6tflite11tflm_signal12FftAutoScaleEPKsiPs
    scale_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$scale" '$3 == name { print $1 }')
    scale_base=$((16#$scale_symbol))
    printf -v scale_start '0x%x' "$((scale_base + 0x4c))"
    printf -v scale_exit '0x%x' "$((scale_base + 0x5c))"
    h="$scale_start:$scale_exit"
    patches+=("$scale+0x4c:16=$here/candidates/fft_auto_scale_schedule.s")
    ranges+=",$h"
    extra_bindings+=",$h=$out/fft_auto_scale_schedule.rel"
    sed "s/0x8000154/$scale_exit/" "$here/certs/fft_auto_scale_schedule.rel" > "$out/fft_auto_scale_schedule.rel"
fi

if [[ ${1:-} == --log ]]; then
    shift
    cand="$out/tflm-all-proved-with-log.elf"
    log=_ZN6tflite11tflm_signal5Log32Ejj
    table=_ZN6tflite11tflm_signal12_GLOBAL__N_17kLogLutE
    log_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$log" '$3 == name { print $1 }')
    table_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$table" '$3 == name { print $1 }')
    log_base=$((16#$log_symbol))
    table_base=$((16#$table_symbol))
    printf -v log_start '0x%x' "$((log_base + 0x2e))"
    printf -v log_exit '0x%x' "$((log_base + 0x72))"
    i="$log_start:$log_exit"
    sed -e "s/^\.equ log_table_lo,.*/.equ log_table_lo, $((table_base & 0xffff))/" \
        -e "s/^\.equ log_table_hi,.*/.equ log_table_hi, $((table_base >> 16))/" \
        "$here/candidates/log32_interp_schedule.s" > "$out/log32_interp_schedule.s"
    patches+=("$log+0x2e:68=$out/log32_interp_schedule.s")
    ranges+=",$i"
    extra_bindings+=",$i=$out/log32_interp_schedule.rel"
    sed "s/0x800054a/$log_exit/" "$here/certs/log32_interp_schedule.rel" > "$out/log32_interp_schedule.rel"
fi

if [[ ${1:-} == --spectral ]]; then
    shift
    cand="$out/tflm-all-proved-with-spectral.elf"
    spectral=_ZN6tflite11tflm_signal29FilterbankSpectralSubtractionEPKNS0_25SpectralSubtractionConfigEPKjPjS6_
    spectral_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$spectral" '$3 == name { print $1 }')
    spectral_base=$((16#$spectral_symbol))
    printf -v spectral_start '0x%x' "$((spectral_base + 0x48))"
    printf -v spectral_exit '0x%x' "$((spectral_base + 0x7a))"
    j="$spectral_start:$spectral_exit"
    patches+=("$spectral+0x48:50=$here/candidates/filterbank_spectral_schedule.s")
    ranges+=",$j"
    extra_bindings+=",$j=$out/filterbank_spectral_schedule.rel"
    sed "s/0x800032a/$spectral_exit/" "$here/certs/filterbank_spectral_schedule.rel" > "$out/filterbank_spectral_schedule.rel"
fi

if [[ ${1:-} == --maxabs ]]; then
    shift
    cand="$out/tflm-all-proved-with-maxabs.elf"
    maxabs=_ZN6tflite11tflm_signal8MaxAbs16EPKsi
    maxabs_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$maxabs" '$3 == name { print $1 }')
    maxabs_base=$((16#$maxabs_symbol))
    printf -v maxabs_start '0x%x' "$((maxabs_base + 0x70))"
    printf -v maxabs_exit '0x%x' "$((maxabs_base + 0x7e))"
    k="$maxabs_start:$maxabs_exit"
    patches+=("$maxabs+0x70:14=$here/candidates/max_abs16_last_sample.s")
    ranges+=",$k"
    extra_bindings+=",$k=$out/max_abs16_last_sample.rel"
    sed "s/0x8000086/$maxabs_exit/" "$here/certs/max_abs16_last_sample.rel" > "$out/max_abs16_last_sample.rel"
fi

if [[ ${1:-} == --pcan ]]; then
    shift
    cand="$out/tflm-all-proved-with-pcan.elf"
    pcan=_ZN6tflite11tflm_signal29ApplyPcanAutoGainControlFixedEPKsiPKjPji
    pcan_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$pcan" '$3 == name { print $1 }')
    pcan_base=$((16#$pcan_symbol))
    printf -v pcan_start '0x%x' "$((pcan_base + 0x92))"
    printf -v pcan_exit '0x%x' "$((pcan_base + 0xb6))"
    l="$pcan_start:$pcan_exit"
    patches+=("$pcan+0x92:36=$here/candidates/pcan_interp_schedule.s")
    ranges+=",$l"
    extra_bindings+=",$l=$out/pcan_interp_schedule.rel"
    sed "s/0x800012e/$pcan_exit/" "$here/certs/pcan_interp_schedule.rel" > "$out/pcan_interp_schedule.rel"
fi

if [[ ${1:-} == --accumulate ]]; then
    shift
    cand="$out/tflm-all-proved-with-accumulate.elf"
    accumulate=_ZN6tflite11tflm_signal28FilterbankAccumulateChannelsEPKNS0_16FilterbankConfigEPKjPy
    accumulate_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$accumulate" '$3 == name { print $1 }')
    accumulate_base=$((16#$accumulate_symbol))
    printf -v accumulate_start '0x%x' "$((accumulate_base + 0xfc))"
    printf -v accumulate_exit '0x%x' "$((accumulate_base + 0x156))"
    m="$accumulate_start:$accumulate_exit"
    patches+=("$accumulate+0x108:78=$here/candidates/filterbank_accumulate_schedule.s")
    ranges+=",$m"
    extra_bindings+=",$m=$out/filterbank_accumulate_schedule.rel"
    sed "s/0x800015e/$accumulate_exit/" "$here/certs/filterbank_accumulate_schedule.rel" > "$out/filterbank_accumulate_schedule.rel"
fi

if [[ ${1:-} == --log-archive ]]; then
    shift
    cand="$out/tflm-library-candidate.elf"
    log=_ZN6tflite11tflm_signal5Log32Ejj
    log_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$log" '$3 == name { print $1 }')
    log_base=$((16#$log_symbol))
    printf -v log_start '0x%x' "$((log_base + 0x38))"
    printf -v log_exit '0x%x' "$((log_base + 0x72))"
    log_region="$log_start:$log_exit"
    patches+=("$log+0x38:58=$here/candidates/log32_after_relocation.s")
    ranges+=",$log_region"
    extra_bindings+=",$log_region=$out/log32_after_relocation.rel"
    sed "s/0x800054a/$log_exit/" "$here/certs/log32_after_relocation.rel" > "$out/log32_after_relocation.rel"
fi

python3 "$patch" "$orig" "$cand" "${patches[@]}"
sed 's/0x8000234/0x800049c/' "$here/certs/kf_bfly4_204.rel" > "$out/kf_bfly4_204.rel"
sed 's/0x80002c4/0x800052c/' "$here/certs/kf_bfly4_26e.rel" > "$out/kf_bfly4_26e.rel"
bindings="$a=$here/certs/apply_window_first_schedule.rel,$b=$out/kf_bfly4_204.rel,$c=$out/kf_bfly4_26e.rel"
sha256sum "$cand"
"${NOCOMPILER:-nocompiler}" equiv prove "$orig" "$cand" --in-place \
    --function "$ranges" --cert "$bindings$extra_bindings" "${outputs[@]}" "${lemmas[@]}" "$@"
