#!/usr/bin/env bash
# Usage: build_proved.sh TFLM_DIR KISS_FFT_DIR OUT_DIR
set -euo pipefail
src=$1
fft=$2
out=$3
here=$(cd "$(dirname "$0")" && pwd)
runtime="$here/../../cmsis-nn/cortex-m/support"
"$here/build.sh" "$src" "$out/signal"
"$here/build_fft.sh" "$fft" "$out/fft"
ld.lld --gc-sections --build-id=none -T "$runtime/m7.ld"     -u _ZN6tflite11tflm_signal16SpectrumToEnergyEPK7ComplexIsEiiiPj     -u _ZN11tflm_signal11ApplyWindowEPKsS1_iiPs -u kf_work     "$out/signal/energy.o" "$out/signal/window.o" "$out/fft/kiss_fft-global.o"     "$out/fft/fft-runtime.o" "$out/signal/rt.o" -o "$out/tflm-proved.elf"
sha256sum "$out/tflm-proved.elf"
