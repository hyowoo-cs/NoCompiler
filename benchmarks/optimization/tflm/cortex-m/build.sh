#!/usr/bin/env bash
# Usage: build.sh TFLM_DIR OUT_DIR
set -euo pipefail

src=$1
out=$2
here=$(cd "$(dirname "$0")" && pwd)
runtime="$here/../../cmsis-nn/cortex-m/support"
CC=${CC:-$HOME/.local/opt/llvm23/clang-23}
HDR=${HDR:-$(clang -print-resource-dir)/include}
flags=(--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mthumb -mfloat-abi=hard -mfpu=fpv5-d16 -O3
       -ffunction-sections -isystem "$runtime" -isystem "$here/support" -idirafter "$HDR" -I "$src")
mkdir -p "$out"
for source in energy window; do
    "$CC" "${flags[@]}" -c "$src/signal/src/$source.cc" -o "$out/$source.o"
done
"$CC" "${flags[@]}" -ffreestanding -c "$runtime/rt.c" -o "$out/rt.o"
ld.lld --build-id=none -T "$runtime/m7.ld" "$out"/{energy,window,rt}.o -o "$out/signal.elf"
sha256sum "$out/signal.elf"
