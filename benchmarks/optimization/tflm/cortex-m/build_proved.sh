#!/usr/bin/env bash
# Usage: build_proved.sh TFLM_DIR KISS_FFT_DIR OUT_DIR [--sqrt [--filterbank-sqrt [--scale [--log [--spectral [--pcan]]]]]]
set -euo pipefail
src=$1
fft=$2
out=$3
here=$(cd "$(dirname "$0")" && pwd)
runtime="$here/../../cmsis-nn/cortex-m/support"
"$here/build.sh" "$src" "$out/signal"
"$here/build_fft.sh" "$fft" "$out/fft"
link_objects=(
    "$out/signal/energy.o" "$out/signal/window.o"
    "$out/fft/kiss_fft-global.o" "$out/fft/fft-runtime.o"
    "$out/signal/rt.o"
)
roots=(-u _ZN6tflite11tflm_signal16SpectrumToEnergyEPK7ComplexIsEiiiPj
       -u _ZN11tflm_signal11ApplyWindowEPKsS1_iiPs -u kf_work)
if [[ ${4:-} == --sqrt ]]; then
    "$here/build.sh" "$src" "$out/sqrt" sqrt
    link_objects+=("$out/sqrt/square_root_32.o" "$out/sqrt/msb_32.o")
    roots+=(-u _ZN6tflite11tflm_signal6Sqrt32Ej)
fi
if [[ ${5:-} == --filterbank-sqrt ]]; then
    "$here/build.sh" "$src" "$out/filterbank" filterbank
    link_objects+=("$out/filterbank/filter_bank_square_root.o"
                   "$out/filterbank/square_root_64.o" "$out/filterbank/msb_64.o")
    roots+=(-u _ZN6tflite11tflm_signal14FilterbankSqrtEPKyiiPj)
fi
if [[ ${6:-} == --scale ]]; then
    "$here/build.sh" "$src" "$out/scale" maxabs
    link_objects+=("$out/scale/max_abs.o" "$out/scale/fft_auto_scale.o")
    roots+=(-u _ZN6tflite11tflm_signal12FftAutoScaleEPKsiPs)
fi
if [[ ${7:-} == --log ]]; then
    link_objects+=("$out/filterbank/log.o")
    roots+=(-u _ZN6tflite11tflm_signal5Log32Ejj)
fi
if [[ ${8:-} == --spectral ]]; then
    link_objects+=("$out/filterbank/filter_bank.o" "$out/filterbank/filter_bank_spectral_subtraction.o")
    roots+=(-u _ZN6tflite11tflm_signal28FilterbankAccumulateChannelsEPKNS0_16FilterbankConfigEPKjPy
           -u _ZN6tflite11tflm_signal29FilterbankSpectralSubtractionEPKNS0_25SpectralSubtractionConfigEPKjPjS6_)
fi
if [[ ${9:-} == --pcan ]]; then
    "$here/build.sh" "$src" "$out/pcan" pcan
    link_objects+=("$out/pcan/pcan_argc_fixed.o")
    roots+=(-u _ZN6tflite11tflm_signal29ApplyPcanAutoGainControlFixedEPKsiPKjPji)
fi
ld.lld --gc-sections --build-id=none -T "$runtime/m7.ld" \
    "${roots[@]}" "${link_objects[@]}" -o "$out/tflm-proved.elf"
sha256sum "$out/tflm-proved.elf"
