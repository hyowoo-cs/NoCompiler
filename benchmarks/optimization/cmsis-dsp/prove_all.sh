#!/usr/bin/env bash
# Usage: prove_all.sh OUT_DIR [additional equiv prove options]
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

python3 "$patch" "$orig" "$candidate"     "$dot=$here/candidates/dot_prod_q15.s"     "$power+0x10:26=$here/candidates/power_q15_schedule.s"     "arm_fir_q15+0x2a8:48=$here/candidates/schedule_80002b0.s"     "arm_fir_q15+0x3c8:46=$here/candidates/schedule_80003d0.s"     "arm_biquad_cascade_df1_q15+0x68:94=$here/candidates/schedule_8000718.s"     "arm_mat_mult_q15+0x98:34=$here/candidates/mat_mult_q15_loop.s"     "arm_conv_q15+0x180:34=$here/candidates/conv_q15_loop.s"

# Only the matrix and convolution endpoints move when their objects are
# linked after the other filters.
sed 's/0x80000c2/0x8000a0a/' "$cert/mat_mult_q15_loop.rel" > "$out/mat_q15.rel"
sed 's/0x800071a/0x8001062/' "$cert/conv_q15_loop.rel" > "$out/conv_q15.rel"
bindings="$dot=$cert/dot_prod_q15.rel,$power=$cert/power_q15_filters_power.rel"
bindings+=",$fir1=$cert/fir_q15_loop_2b0.rel,$fir2=$cert/fir_q15_loop_3d0.rel"
bindings+=",$biquad=$cert/biquad_df1_q15_loop.rel,$mat=$out/mat_q15.rel,$conv=$out/conv_q15.rel"
sha256sum "$candidate"
"${NOCOMPILER:-nocompiler}" equiv prove "$orig" "$candidate" --in-place     --function "$dot,$power,$fir1,$fir2,$biquad,$mat,$conv" --cert "$bindings" "$@"
