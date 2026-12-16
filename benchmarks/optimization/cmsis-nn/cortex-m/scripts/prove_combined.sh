#!/usr/bin/env bash
# Usage: prove_combined.sh ORIGINAL.elf PATCHED.elf [--row-offset] [additional equiv prove options]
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
python3 "$here/scripts/patch_inplace.py" "$orig" "$candidate" "${patches[@]}"

bindings="$s8=$cert/s8_to_s16_unordered_with_offset.rel,$mat=$cert/mat_mult_kernel_s8_s16_2x2.rel"
bindings+=",$vec1=$cert/vec_mat_mult_t_s8_9470.rel,$vec2=$cert/vec_mat_mult_t_s8_9770.rel"
bindings+=",$vecs4_1=$cert/vec_mat_mult_t_s4_8e48.rel,$vecs4_2=$cert/vec_mat_mult_t_s4_9010.rel"
sha256sum "$candidate"
"${NOCOMPILER:-nocompiler}" equiv prove "$orig" "$candidate" --in-place \
    --function "$ranges" --cert "$bindings$extra_bindings" "$@"
