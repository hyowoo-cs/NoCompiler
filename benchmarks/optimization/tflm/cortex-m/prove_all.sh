#!/usr/bin/env bash
# Usage: prove_all.sh OUT_DIR [additional equiv prove options]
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

python3 "$patch" "$orig" "$cand"     "$window+0x38:28=$here/candidates/apply_window_first_schedule.s"     "kf_work+0x204:40=$here/candidates/kf_bfly4_schedule_204.s"     "kf_work+0x26e:78=$here/candidates/kf_bfly4_schedule_26e.s"
sed 's/0x8000234/0x800049c/' "$here/certs/kf_bfly4_204.rel" > "$out/kf_bfly4_204.rel"
sed 's/0x80002c4/0x800052c/' "$here/certs/kf_bfly4_26e.rel" > "$out/kf_bfly4_26e.rel"
bindings="$a=$here/certs/apply_window_first_schedule.rel,$b=$out/kf_bfly4_204.rel,$c=$out/kf_bfly4_26e.rel"
sha256sum "$cand"
"${NOCOMPILER:-nocompiler}" equiv prove "$orig" "$cand" --in-place     --function "$a,$b,$c" --cert "$bindings" "$@"
