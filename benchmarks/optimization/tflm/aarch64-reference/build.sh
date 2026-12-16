#!/usr/bin/env bash
# Usage: build.sh TFLM_DIR OUT_DIR
set -euo pipefail
src=$1
out=$2
here=$(cd "$(dirname "$0")" && pwd)
CXX=${CXX:-aarch64-none-elf-g++}
flags=(-O3 -DNDEBUG -mcpu=cortex-a78 -fno-exceptions -fPIC -ffunction-sections -I "$src")
mkdir -p "$out"
"$CXX" "${flags[@]}" -c "$here/reference.cc" -o "$out/reference.o"
"$CXX" "${flags[@]}" -c "$src/tensorflow/lite/micro/kernels/internal/common.cc" -o "$out/common.o"
ld.lld -shared -Bsymbolic --build-id=none "$out/reference.o" "$out/common.o" -o "$out/reference.so"
sha256sum "$out/reference.so"
