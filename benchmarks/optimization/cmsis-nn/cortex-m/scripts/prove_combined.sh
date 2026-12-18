#!/usr/bin/env bash
# Usage: prove_combined.sh ORIGINAL.elf PATCHED.elf [--row-offset] [--pool-depthwise] [--elementwise-mul] [--elementwise-add] [--softmax] [--matrix-s4] [--maxpool] [additional equiv prove options]
set -euo pipefail
orig=$1
candidate=$2
shift 2
here=$(cd "$(dirname "$0")/.." && pwd)
cert="$here/certs"
s8=arm_s8_to_s16_unordered_with_offset
mat=0x8010770:0x80107ce
vec1=0x8019470:0x80194a8
vec2=0x8019770:0x80197a8
vecs4_1=0x8018e48:0x8018eb8
vecs4_2=0x8019010:0x8019080

patches=(
    "$s8=$here/candidates/s8_to_s16_unordered_with_offset.s"
    "arm_nn_mat_mult_kernel_s8_s16+0x238:94=$here/candidates/mat_mult_kernel_s8_s16_2x2.s"
    "arm_nn_vec_mat_mult_t_s8+0x188:56=$here/candidates/vec_mat_mult_t_s8_8019470.s"
    "arm_nn_vec_mat_mult_t_s8+0x488:56=$here/candidates/vec_mat_mult_t_s8_8019770.s"
    "arm_nn_vec_mat_mult_t_s4+0x178:112=$here/candidates/vec_mat_mult_t_s4_0.s"
    "arm_nn_vec_mat_mult_t_s4+0x340:112=$here/candidates/vec_mat_mult_t_s4_1.s"
)
ranges="$s8,$mat,$vec1,$vec2,$vecs4_1,$vecs4_2"
extra_bindings=
if [[ ${1:-} == --row-offset ]]; then
    shift
    row=0x800ecf8:0x800ed50
    patches+=("arm_nn_mat_mult_kernel_row_offset_s8_s16+0x220:88=$here/candidates/mat_mult_row_offset_loop.s")
    ranges+=",$row"
    extra_bindings=",$row=$cert/mat_mult_row_offset_loop.rel"
fi
if [[ ${1:-} == --pool-depthwise ]]; then
    shift
    avg_head=0x8000766:0x8000770
    avg_tail=0x80007a4:0x80007aa
    depthwise=0x8008b40:0x8008bc0
    patches+=(
        "arm_avgpool_s8+0x218:74=$here/candidates/avgpool_schedule.s"
        "arm_depthwise_conv_s8_opt+0x498:128=$here/candidates/depthwise_opt_schedule.s"
    )
    ranges+=",$avg_head,$avg_tail,$depthwise"
    extra_bindings+=",$avg_head=$cert/avgpool_schedule_head.rel,$avg_tail=$cert/avgpool_schedule_tail.rel"
    extra_bindings+=",$depthwise=$cert/depthwise_opt_schedule.rel"
fi
lemmas=()
if [[ ${1:-} == --elementwise-mul ]]; then
    shift
    mul=0x800a50a:0x800a536
    patches+=("arm_elementwise_mul_s8+0x72:44=$here/candidates/elementwise_mul_s8_lanes.s")
    ranges="$mul,$ranges"
    extra_bindings+=",$mul=$cert/elementwise_mul_s8_lanes.rel"
    lemmas=(--lemmas "$mul=$cert/elementwise_mul_s8_lanes.lem")
fi
if [[ ${1:-} == --elementwise-add ]]; then
    shift
    add=0x800936a:0x80093b0
    patches+=("arm_elementwise_add_s8+0xba:70=$here/candidates/elementwise_add_s8_lanes.s")
    ranges="$add,$ranges"
    extra_bindings+=",$add=$cert/elementwise_add_s8_lanes.rel"
    proof="$add=$cert/elementwise_add_s8_lanes.lem"
    if [[ ${#lemmas[@]} -eq 0 ]]; then
        lemmas=(--lemmas "$proof")
    else
        lemmas[1]+=",$proof"
    fi
fi
if [[ ${1:-} == --softmax ]]; then
    shift
    softmax=0x80158a0:0x80158d2
    patches+=("arm_nn_softmax_common_s8+0x90:50=$here/candidates/softmax_s8_scalar_schedule.s")
    ranges+=",$softmax"
    extra_bindings+=",$softmax=$cert/softmax_s8_scalar_schedule.rel"
fi
if [[ ${1:-} == --matrix-s4 ]]; then
    shift
    mats4=0x800ff52:0x800ff86
    patches+=("arm_nn_mat_mult_kernel_s4_s16+0x332:52=$here/candidates/mat_mult_kernel_s4_s16_schedule.s")
    ranges+=",$mats4"
    extra_bindings+=",$mats4=$cert/mat_mult_kernel_s4_s16_schedule.rel"
fi
if [[ ${1:-} == --maxpool ]]; then
    shift
    maxpool=0x800c4f6:0x800c500
    patches+=("arm_max_pool_s8+0xad2:2=$here/candidates/maxpool_skip_duplicate.s")
    ranges+=",$maxpool"
    extra_bindings+=",$maxpool=$cert/maxpool_skip_duplicate.rel"
fi
python3 "$here/scripts/patch_inplace.py" "$orig" "$candidate" "${patches[@]}"

bindings="$s8=$cert/s8_to_s16_unordered_with_offset.rel,$mat=$cert/mat_mult_kernel_s8_s16_2x2.rel"
bindings+=",$vec1=$cert/vec_mat_mult_t_s8_9470.rel,$vec2=$cert/vec_mat_mult_t_s8_9770.rel"
bindings+=",$vecs4_1=$cert/vec_mat_mult_t_s4_8e48.rel,$vecs4_2=$cert/vec_mat_mult_t_s4_9010.rel"
sha256sum "$candidate"
"${NOCOMPILER:-nocompiler}" equiv prove "$orig" "$candidate" --in-place \
    --function "$ranges" --cert "$bindings$extra_bindings" "${lemmas[@]}" "$@"
