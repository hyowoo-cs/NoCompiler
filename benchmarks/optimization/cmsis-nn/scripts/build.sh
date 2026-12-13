#!/bin/sh
# Build CMSIS-NN v8.0.0 (pinned) as an AArch64 shared library: pure-C path (no DSP/MVE on AArch64), -O3 -fPIC,
# zig 0.16.0's clang, aarch64-linux-gnu, NEON baseline, no -mcpu.
# usage: build.sh [WORK=~/work/tflm]   -> WORK/cmsis-nn/build-a64/libcmsis-nn.so
set -eu
W=${1:-$HOME/work/tflm}
REV=13c97dbb6f781d4aab38ed34e6e441f42b79aff4   # tag v8.0.0
S=$W/cmsis-nn
[ -d "$S" ] || git clone -q --depth 1 --branch v8.0.0 https://github.com/ARM-software/CMSIS-NN "$S"
[ "$(git -C "$S" rev-parse HEAD)" = "$REV" ] || { echo "unexpected CMSIS-NN revision" >&2; exit 1; }
B=$S/build-a64
mkdir -p "$B/obj"
CFLAGS="-target aarch64-linux-gnu -O3 -fPIC -DARM_NN_ENABLE_F32=0 -DARM_NN_ENABLE_F16=0 -I$S/Include -ffunction-sections"
find "$S/Source" -name '*.c' -not -path '*/Bindings/*' -not -name '*_f16*' -not -name '*_f32*' | sort | while read -r f; do
  o=$B/obj/$(basename "$f" .c).o
  zig cc $CFLAGS -c "$f" -o "$o"
done
zig cc -target aarch64-linux-gnu -shared -Wl,-soname,libcmsis-nn.so -o "$B/libcmsis-nn.so" "$B"/obj/*.o
sha256sum "$B/libcmsis-nn.so"
