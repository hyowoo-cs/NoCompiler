#!/usr/bin/env bash
# Usage: build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT_DIR [filters|matrix-convolution|basic|more-filters|transforms|rms|filters-power|all-proved|all-schedules|all-schedules-mult|all-schedules-rfft|all-schedules-interp|all-schedules-complete]
set -euo pipefail

src=$1
core=$2
out=$3
target=${4:-filters}
case "$target" in
    filters)
        sources=(FilteringFunctions/arm_fir_q15 FilteringFunctions/arm_biquad_cascade_df1_q15 BasicMathFunctions/arm_dot_prod_q15)
        image=cmsis-dsp-m7.elf
        ;;
    filters-power)
        sources=(FilteringFunctions/arm_fir_q15 FilteringFunctions/arm_biquad_cascade_df1_q15
                 BasicMathFunctions/arm_dot_prod_q15 StatisticsFunctions/arm_power_q15)
        image=filters-power.elf
        ;;
    all-proved|all-schedules|all-schedules-mult|all-schedules-rfft|all-schedules-interp|all-schedules-complete)
        sources=(FilteringFunctions/arm_fir_q15 FilteringFunctions/arm_biquad_cascade_df1_q15
                 BasicMathFunctions/arm_dot_prod_q15 StatisticsFunctions/arm_power_q15
                 MatrixFunctions/arm_mat_mult_q15 MatrixFunctions/arm_mat_trans_q15 FilteringFunctions/arm_conv_q15)
        image=all-proved.elf
        if [[ "$target" == all-schedules* ]]; then
            sources+=(FilteringFunctions/arm_correlate_q15 FilteringFunctions/arm_fir_decimate_q15
                      FilteringFunctions/arm_biquad_cascade_df1_q31 StatisticsFunctions/arm_rms_q15
                      FastMathFunctions/arm_sqrt_q15 CommonTables/arm_common_tables)
            image=$target.elf
            if [[ "$target" == all-schedules-mult || "$target" == all-schedules-rfft || "$target" == all-schedules-interp || "$target" == all-schedules-complete ]]; then
                sources+=(BasicMathFunctions/arm_mult_q15)
            fi
            if [[ "$target" == all-schedules-rfft || "$target" == all-schedules-interp || "$target" == all-schedules-complete ]]; then
                sources+=(TransformFunctions/arm_cfft_q15 TransformFunctions/arm_rfft_q15
                          TransformFunctions/arm_cfft_radix4_q15 TransformFunctions/arm_bitreversal
                          TransformFunctions/arm_bitreversal2 BasicMathFunctions/arm_shift_q15)
            fi
            if [[ "$target" == all-schedules-interp || "$target" == all-schedules-complete ]]; then
                sources+=(FilteringFunctions/arm_fir_interpolate_q15)
            fi
            if [[ "$target" == all-schedules-complete ]]; then
                sources+=(FilteringFunctions/arm_fir_q31)
            fi
        fi
        ;;
    matrix-convolution)
        sources=(MatrixFunctions/arm_mat_mult_q15 MatrixFunctions/arm_mat_trans_q15 FilteringFunctions/arm_conv_q15)
        image=dsp.elf
        ;;
    more-filters)
        sources=(FilteringFunctions/arm_correlate_q15 FilteringFunctions/arm_fir_decimate_q15
                 FilteringFunctions/arm_fir_interpolate_q15 FilteringFunctions/arm_fir_q31
                 FilteringFunctions/arm_biquad_cascade_df1_q31)
        image=more-filters.elf
        ;;
    transforms)
        sources=(TransformFunctions/arm_cfft_q15 TransformFunctions/arm_rfft_q15
                 TransformFunctions/arm_cfft_radix4_q15 TransformFunctions/arm_bitreversal
                 TransformFunctions/arm_bitreversal2 BasicMathFunctions/arm_shift_q15)
        image=transforms.elf
        ;;
    rms)
        sources=(StatisticsFunctions/arm_rms_q15 FastMathFunctions/arm_sqrt_q15 CommonTables/arm_common_tables)
        image=rms.elf
        ;;
    basic)
        sources=(BasicMathFunctions/arm_mult_q15 StatisticsFunctions/arm_power_q15)
        image=basic.elf
        ;;
    *) echo "unknown target: $target" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
runtime="$here/../cmsis-nn/cortex-m/support"
CC=${CC:-$HOME/.local/opt/llvm23/clang-23}
HDR=${HDR:-$(clang -print-resource-dir)/include}
flags=(--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mthumb -mfloat-abi=hard -mfpu=fpv5-d16 -O3
       -ffunction-sections -DARM_MATH_LOOPUNROLL -isystem "$runtime" -isystem "$here/support"
       -idirafter "$HDR" -I "$src/Include" -I "$src/PrivateInclude" -I "$core")

link_flags=()
if [[ "$target" == rms ]]; then
    flags+=(-fdata-sections)
    link_flags=(--gc-sections -u arm_rms_q15)
fi
mkdir -p "$out/obj"
objects=()
for source in "${sources[@]}"; do
    obj="$out/obj/${source##*/}.o"
    "$CC" "${flags[@]}" -c "$src/Source/$source.c" -o "$obj"
    objects+=("$obj")
done
rt_flags=()
[[ "$target" == filters ]] || rt_flags=(-ffreestanding)
"$CC" "${flags[@]}" "${rt_flags[@]}" -c "$runtime/rt.c" -o "$out/obj/rt.o"
if [[ "$target" == rms || "$target" == all-schedules* ]]; then
    "$CC" "${flags[@]}" -ffreestanding -c "$here/support/ldivmod.c" -o "$out/obj/ldivmod-c.o"
    "$CC" "${flags[@]}" -c "$here/support/ldivmod.s" -o "$out/obj/ldivmod-s.o"
    objects+=("$out/obj/ldivmod-c.o" "$out/obj/ldivmod-s.o")
fi
ld.lld "${link_flags[@]}" --build-id=none -T "$runtime/m7.ld" "${objects[@]}" "$out/obj/rt.o" -o "$out/$image"
sha256sum "$out/$image"
