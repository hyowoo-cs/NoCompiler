#!/usr/bin/env bash
# Usage: build_thumb_archives.sh WORK_DIR OUT_DIR
set -euo pipefail

work=$1
out=$2
tool=${NOCOMPILER:-nocompiler}
mkdir -p "$out"
for lib in libcmsis-nn libcmsis-dsp libtflm-signal; do
    if [[ -e "$out/$lib.a" || -e "$out/$lib-patched.a" ]]; then
        echo "Output archive already exists: $out/$lib" >&2
        exit 2
    fi
done

mapfile -t nn < <(find "$work/pool-repro/obj" -name '*.o' ! -name rt.o | sort)
mapfile -t dsp < <(find "$work/dsp-complete/obj" -name '*.o' ! -name rt.o ! -name 'ldivmod-*.o' | sort)
tflm="$work/tflm-complete"
llvm-ar rcsD "$out/libcmsis-nn.a" "${nn[@]}"
llvm-ar rcsD "$out/libcmsis-dsp.a" "${dsp[@]}"
llvm-ar rcsD "$out/libtflm-signal.a" \
    "$tflm/signal/"{energy,window}.o "$tflm/fft/kiss_fft.o" \
    "$tflm/sqrt/"{square_root_32,msb_32}.o \
    "$tflm/filterbank/"{filter_bank,filter_bank_spectral_subtraction,filter_bank_square_root,log,square_root_64,msb_64}.o \
    "$tflm/scale/"{max_abs,fft_auto_scale}.o "$tflm/pcan/pcan_argc_fixed.o"

"$tool" archive-check --write "$out/libcmsis-nn.a" "$out/libcmsis-nn-patched.a" \
    "$work/pool-repro/cmsis-nn-m7.elf" "$work/cmsis-nn-maxpool.elf" \
    "$work/cmsis-nn-maxpool.jsonl" > "$out/cmsis-nn.json"
"$tool" archive-check --write "$out/libcmsis-dsp.a" "$out/libcmsis-dsp-patched.a" \
    "$work/dsp-complete/all-schedules-complete.elf" "$work/dsp-complete/all-schedules-complete-candidate.elf" \
    "$work/dsp-complete/verdict.jsonl" > "$out/cmsis-dsp.json"
"$tool" archive-check --write "$out/libtflm-signal.a" "$out/libtflm-signal-patched.a" \
    "$work/tflm-library/tflm-proved.elf" "$work/tflm-library/tflm-library-candidate.elf" \
    "$work/tflm-library/verdict.jsonl" > "$out/tflm-signal.json"
