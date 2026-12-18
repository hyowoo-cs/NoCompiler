#!/usr/bin/env bash
# Usage: build_fft.sh KISS_FFT_DIR OUT_DIR
set -euo pipefail

src=$1
out=$2
here=$(cd "$(dirname "$0")" && pwd)
runtime="$here/../../cmsis-nn/cortex-m/support"
CC=${CC:-$HOME/.local/opt/llvm23/clang-23}
HDR=${HDR:-$(clang -print-resource-dir)/include}
flags=(--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mthumb -mfloat-abi=hard -mfpu=fpv5-d16 -O3
       -ffunction-sections -isystem "$runtime" -isystem "$here/support/fft" -idirafter "$HDR")
mkdir -p "$out"
"$CC" "${flags[@]}" -DFIXED_POINT=16 -DNDEBUG -c "$src/kiss_fft.c" -o "$out/kiss_fft.o"
llvm-objcopy --globalize-symbol=kf_work "$out/kiss_fft.o" "$out/kiss_fft-global.o"
"$CC" "${flags[@]}" -ffreestanding -c "$runtime/rt.c" -o "$out/fft-rt.o"
"$CC" "${flags[@]}" -ffreestanding -c "$here/support/fft/alloc.c" -o "$out/fft-runtime.o"
ld.lld --gc-sections -u kf_work --build-id=none -T "$runtime/m7.ld"     "$out"/{kiss_fft-global,fft-runtime,fft-rt}.o -o "$out/fft.elf"
sha256sum "$out/fft.elf"
