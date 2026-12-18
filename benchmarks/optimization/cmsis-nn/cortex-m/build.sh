#!/usr/bin/env bash
# CMSIS-NN v8.0.0 (13c97dbb) for Cortex-M7 (ARMv7E-M + DSP, FPv5 hard float), -O3, clang 23, one
# static ET_EXEC (every kernel kept: no --gc-sections). Usage: build.sh CMSIS_NN_DIR OUT_DIR
set -euo pipefail
src=$1; out=$2; here=$(cd "$(dirname "$0")" && pwd)
CC=${CC:-$HOME/.local/opt/llvm23/clang-23}
# this clang-23 install has only stddef.h/stdint.h in its resource directory: the rest of the
# compiler headers (limits.h, arm_acle.h) from the system clang's
HDR=${HDR:-$(clang -print-resource-dir)/include}
mkdir -p "$out/obj"
flags=(--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mthumb -mfloat-abi=hard -mfpu=fpv5-d16 -O3
       -ffunction-sections -isystem "$here/support" -idirafter "$HDR" -I "$src/Include")
n=0
while IFS= read -r f; do
    o="$out/obj/$(basename "${f%.c}").o"
    "$CC" "${flags[@]}" -c "$f" -o "$o"; n=$((n+1))
done < <(find "$src/Source" -name '*.c' ! -name '*_f16.c' ! -name '*_f32.c' | sort)   # integer kernels (the float ones need ARM_NN float config)
rt_flags=()
if [[ ${RT_FREESTANDING:-0} == 1 ]]; then
    # Some kernels call EABI copies. Compile their implementations without builtin recognition.
    rt_flags=(-ffreestanding)
fi
"$CC" "${flags[@]}" "${rt_flags[@]}" -c "$here/support/rt.c" -o "$out/obj/rt.o"
ld.lld --build-id=none -T "$here/support/m7.ld" "$out"/obj/*.o -o "$out/cmsis-nn-m7.elf"
echo "$n sources"; sha256sum "$out/cmsis-nn-m7.elf"
