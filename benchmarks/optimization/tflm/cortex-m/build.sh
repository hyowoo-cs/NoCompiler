#!/usr/bin/env bash
# Usage: build.sh TFLM_DIR OUT_DIR [signal|sqrt|maxabs|filterbank|pcan]
set -euo pipefail

src=$1
out=$2
target=${3:-signal}
case "$target" in
    signal) sources=(energy window) ;;
    sqrt) sources=(square_root_32 msb_32) ;;
    maxabs) sources=(max_abs fft_auto_scale msb_32) ;;
    filterbank) sources=(filter_bank filter_bank_spectral_subtraction filter_bank_square_root log square_root_64 square_root_32 msb_64 msb_32) ;;
    pcan) sources=(pcan_argc_fixed msb_32) ;;
    *) echo "unknown target: $target" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
runtime="$here/../../cmsis-nn/cortex-m/support"
CC=${CC:-$HOME/.local/opt/llvm23/clang-23}
HDR=${HDR:-$(clang -print-resource-dir)/include}
flags=(--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mthumb -mfloat-abi=hard -mfpu=fpv5-d16 -O3
       -ffunction-sections -isystem "$runtime" -isystem "$here/support" -idirafter "$HDR" -I "$src")
if [[ "$target" == pcan ]]; then
    flags+=(-DNDEBUG -DTF_LITE_STRIP_ERROR_STRINGS -DTF_LITE_MCU_DEBUG_LOG)
fi
mkdir -p "$out"
objects=()
for source in "${sources[@]}"; do
    "$CC" "${flags[@]}" -c "$src/signal/src/$source.cc" -o "$out/$source.o"
    objects+=("$out/$source.o")
done
"$CC" "${flags[@]}" -ffreestanding -c "$runtime/rt.c" -o "$out/rt.o"
ld.lld --build-id=none -T "$runtime/m7.ld" "${objects[@]}" "$out/rt.o" -o "$out/$target.elf"
sha256sum "$out/$target.elf"
