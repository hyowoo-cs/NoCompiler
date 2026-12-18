#!/usr/bin/env bash
# Usage: prove_all.sh OUT_DIR [--expanded [--mult [--rfft [--interp [--cfft [--fir-q31]]]]]] [additional equiv prove options]
set -euo pipefail
out=$1
shift
here=$(cd "$(dirname "$0")" && pwd)
patch="$here/../cmsis-nn/cortex-m/scripts/patch_inplace.py"
cert="$here/certs"
orig="$out/all-proved.elf"
candidate="$out/all-proved-candidate.elf"
dot=arm_dot_prod_q15
power=arm_power_q15
fir1=0x80002b0:0x80002e0
fir2=0x80003d0:0x80003fe
biquad=0x8000718:0x8000776
mat=0x80009e8:0x8000a0a
conv=0x8001040:0x8001062

patches=(
    "$dot=$here/candidates/dot_prod_q15.s"
    "$power+0x10:26=$here/candidates/power_q15_schedule.s"
    "arm_fir_q15+0x2a8:48=$here/candidates/schedule_80002b0.s"
    "arm_fir_q15+0x3c8:46=$here/candidates/schedule_80003d0.s"
    "arm_biquad_cascade_df1_q15+0x68:94=$here/candidates/schedule_8000718.s"
    "arm_mat_mult_q15+0x98:34=$here/candidates/mat_mult_q15_loop.s"
    "arm_conv_q15+0x180:34=$here/candidates/conv_q15_loop.s"
)
functions="$dot,$power,$fir1,$fir2,$biquad,$mat,$conv"
extra_bindings=
if [[ ${1:-} == --expanded ]]; then
    shift
    orig="$out/all-schedules.elf"
    candidate="$out/all-schedules-candidate.elf"
    corr=0x80018c0:0x8001928
    dec=0x8001f70:0x8001faa
    biquad31=0x8002300:0x80023c4
    rms=0x8002510:0x8002528
    patches+=(
        "arm_correlate_q15+0x210:104=$here/candidates/correlate_q15_schedule.s"
        "arm_fir_decimate_q15+0x148:58=$here/candidates/fir_decimate_q15_schedule.s"
        "arm_biquad_cascade_df1_q31+0x98:196=$here/candidates/biquad_cascade_df1_q31_schedule.s"
        "arm_rms_q15+0x18:24=$here/candidates/rms_q15_schedule.s"
    )
    sed 's/0x8000280/0x8001928/g' "$cert/correlate_q15_loop.rel" > "$out/corr.rel"
    sed 's/0x8000902/0x8001faa/g' "$cert/fir_decimate_q15_loop.rel" > "$out/dec.rel"
    sed 's/0x8001b84/0x80023c4/g' "$cert/biquad_df1_q31_loop.rel" > "$out/biquad31.rel"
    sed -e 's/0x8000020/0x8002510/g' -e 's/0x8000038/0x8002528/g' "$cert/rms_q15_loop.rel" > "$out/rms.rel"
    functions+=",$corr,$dec,$biquad31,$rms"
    extra_bindings=",$corr=$out/corr.rel,$dec=$out/dec.rel,$biquad31=$out/biquad31.rel,$rms=$out/rms.rel"
fi

if [[ ${1:-} == --mult ]]; then
    shift
    orig="$out/all-schedules-mult.elf"
    candidate="$out/all-schedules-mult-candidate.elf"
    mult=0x800265a:0x8002670
    patches+=("arm_mult_q15+0x32:22=$here/candidates/mult_q15_saturation.s")
    sed 's/0x8000050/0x8002670/' "$cert/mult_q15_saturation.rel" > "$out/mult.rel"
    functions+=",$mult"
    extra_bindings+=",$mult=$out/mult.rel"
fi

if [[ ${1:-} == --interp ]]; then
    echo '--interp requires --rfft' >&2
    exit 2
fi
if [[ ${1:-} == --rfft ]]; then
    shift
    orig="$out/all-schedules-rfft.elf"
    candidate="$out/all-schedules-rfft-candidate.elf"
    if [[ ${1:-} == --interp ]]; then
        orig="$out/all-schedules-interp.elf"
        candidate="$out/all-schedules-interp-candidate.elf"
    fi
    if [[ ${1:-} == --interp && ${2:-} == --cfft && ${3:-} == --fir-q31 ]]; then
        orig="$out/all-schedules-complete.elf"
    fi
    rfft_symbol=$(llvm-nm --defined-only "$orig" | awk '$3 == "arm_rfft_q15" { print $1 }')
    rfft_base=$((16#$rfft_symbol))
    printf -v rfft_start '0x%x' "$((rfft_base + 0x9c))"
    printf -v rfft_cut '0x%x' "$((rfft_base + 0xc0))"
    printf -v rfft_exit '0x%x' "$((rfft_base + 0x112))"
    rfft="$rfft_start:$rfft_exit"
    patches+=("arm_rfft_q15+0xc0:52=$here/candidates/rfft_q15_split.s")
    sed -e "s/0x8000508/$rfft_cut/g" -e "s/0x800055a/$rfft_exit/g" \
        "$cert/rfft_q15_split.rel" > "$out/rfft.rel"
    functions+=",$rfft"
    extra_bindings+=",$rfft=$out/rfft.rel"
fi

if [[ ${1:-} == --interp ]]; then
    shift
    interp_symbol=$(llvm-nm --defined-only "$orig" | awk '$3 == "arm_fir_interpolate_q15" { print $1 }')
    interp_base=$((16#$interp_symbol))
    printf -v interp_start '0x%x' "$((interp_base + 0x170))"
    printf -v interp_exit '0x%x' "$((interp_base + 0x180))"
    interp="$interp_start:$interp_exit"
    patches+=("arm_fir_interpolate_q15+0x17e:2=$here/candidates/fir_interp_skip_reload.s")
    sed "s/0x8000d40/$interp_exit/" "$cert/fir_interpolate_q15_reload.rel" > "$out/interp.rel"
    functions+=",$interp"
    extra_bindings+=",$interp=$out/interp.rel"
fi

if [[ ${1:-} == --cfft ]]; then
    shift
    candidate="$out/all-schedules-fft-candidate.elf"
    for symbol in arm_cfft_radix4by2_q15 arm_cfft_radix4by2_inverse_q15; do
        cfft_symbol=$(llvm-nm --defined-only "$orig" | awk -v name="$symbol" '$3 == name { print $1 }')
        cfft_base=$((16#$cfft_symbol))
        printf -v cfft_start '0x%x' "$((cfft_base + 0x80))"
        printf -v cfft_exit '0x%x' "$((cfft_base + 0x128))"
        cfft="$cfft_start:$cfft_exit"
        patches+=("$symbol+0x80:168=$here/candidates/cfft_q15_scale_schedule.s")
        sed "s/0x80001f0/$cfft_exit/" "$cert/cfft_q15_scale_schedule.rel" > "$out/$symbol.rel"
        functions+=",$cfft"
        extra_bindings+=",$cfft=$out/$symbol.rel"
    done
fi

if [[ ${1:-} == --fir-q31 ]]; then
    shift
    candidate="$out/all-schedules-complete-candidate.elf"
    fir31_symbol=$(llvm-nm --defined-only "$orig" | awk '$3 == "arm_fir_q31" { print $1 }')
    fir31_base=$((16#$fir31_symbol))
    printf -v fir31_start '0x%x' "$((fir31_base + 0x34e))"
    printf -v fir31_exit '0x%x' "$((fir31_base + 0x38a))"
    fir31="$fir31_start:$fir31_exit"
    patches+=("arm_fir_q31+0x34e:60=$here/candidates/fir_q31_tail_schedule.s")
    ranges_extra="$out/fir_q31_tail_schedule.rel"
    sed "s/0x8001882/$fir31_exit/" "$cert/fir_q31_tail_schedule.rel" > "$ranges_extra"
    functions+=",$fir31"
    extra_bindings+=",$fir31=$ranges_extra"
fi

python3 "$patch" "$orig" "$candidate" "${patches[@]}"

# Only the matrix and convolution endpoints move when their objects are
# linked after the other filters.
sed 's/0x80000c2/0x8000a0a/' "$cert/mat_mult_q15_loop.rel" > "$out/mat_q15.rel"
sed 's/0x800071a/0x8001062/' "$cert/conv_q15_loop.rel" > "$out/conv_q15.rel"
bindings="$dot=$cert/dot_prod_q15.rel,$power=$cert/power_q15_filters_power.rel"
bindings+=",$fir1=$cert/fir_q15_loop_2b0.rel,$fir2=$cert/fir_q15_loop_3d0.rel"
bindings+=",$biquad=$cert/biquad_df1_q15_loop.rel,$mat=$out/mat_q15.rel,$conv=$out/conv_q15.rel"
sha256sum "$candidate"
"${NOCOMPILER:-nocompiler}" equiv prove "$orig" "$candidate" --in-place \
    --function "$functions" --cert "$bindings$extra_bindings" "$@"
