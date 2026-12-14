#!/bin/sh
# Build TFLite Micro (pinned) with OPTIMIZED_KERNEL_DIR=cmsis_nn for aarch64-linux-gnu, as two shared libraries:
#   libcmsis-nn.so  CMSIS-NN v8.0.0 (../../cmsis-nn/scripts/build.sh), pure C (no DSP/MVE on AArch64), -O3 -fPIC
#   libtflm.so      TFLM's microlite archive without its CMSIS-NN members, linked against libcmsis-nn.so
# and the person_detection / micro_speech tests linked against them (so the tests run the two libraries).
# Kernels -O3 (KERNEL_OPTIMIZATION_LEVEL), core -Os (TFLM default), BUILD_TYPE=release_with_logs.
# usage: build.sh [WORK=~/work/tflm]   -> WORK/out/{libcmsis-nn.so,libtflm.so,person_detection_test,micro_speech_test}
set -eu
W=${1:-$HOME/work/tflm}
HERE=$(cd "$(dirname "$0")" && pwd)
TC=$HERE/toolchain
REV=dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1
S=$W/tflm-src
"$HERE/../../cmsis-nn/scripts/build.sh" "$W"
[ -d "$S" ] || { git clone -q https://github.com/tensorflow/tflite-micro "$S" && git -C "$S" checkout -q $REV; }
[ "$(git -C "$S" rev-parse HEAD)" = "$REV" ] || { echo "unexpected TFLM revision" >&2; exit 1; }
cd "$S"
make -f tensorflow/lite/micro/tools/make/Makefile -j"$(nproc)" TARGET=linux TARGET_ARCH=aarch64 \
  OPTIMIZED_KERNEL_DIR=cmsis_nn CMSIS_NN_PATH="$W/cmsis-nn" CC_TOOL="$TC/zcc" CXX_TOOL="$TC/zcxx" \
  BUILD_TYPE=release_with_logs KERNEL_OPTIMIZATION_LEVEL=-O3 THIRD_PARTY_KERNEL_OPTIMIZATION_LEVEL=-O3 \
  person_detection_test micro_speech_test
G=gen/linux_aarch64_release_with_logs_cmsis_nn_gcc
O=$W/out
mkdir -p "$O"
cp "$W/cmsis-nn/build-a64/libcmsis-nn.so" "$O/"
cp "$G/lib/libtensorflow-microlite.a" "$O/microlite-nocmsis.a"
ar t "$O/microlite-nocmsis.a" | grep '^arm_' | xargs ar d "$O/microlite-nocmsis.a"
"$TC/zcxx" -shared -Wl,-soname,libtflm.so -o "$O/libtflm.so" \
  -Wl,--whole-archive "$O/microlite-nocmsis.a" -Wl,--no-whole-archive -L"$O" -lcmsis-nn -lm
llvm-objcopy --strip-debug "$O/libtflm.so"   # keep .symtab (function names), drop DWARF
GF=$G/obj/core/$G/genfiles/tensorflow/lite/micro
"$TC/zcxx" -o "$O/person_detection_test" "$G"/obj/core/tensorflow/lite/micro/examples/person_detection/*.o \
  "$GF"/examples/person_detection/testdata/*.o "$GF"/models/person_detect_model_data.o -L"$O" -ltflm -lcmsis-nn -lm
"$TC/zcxx" -o "$O/micro_speech_test" "$G"/obj/core/tensorflow/lite/micro/examples/micro_speech/micro_speech_test.o \
  "$GF"/examples/micro_speech/models/*.o "$GF"/examples/micro_speech/testdata/*.o -L"$O" -ltflm -lcmsis-nn -lm
sha256sum "$O/libcmsis-nn.so" "$O/libtflm.so"
