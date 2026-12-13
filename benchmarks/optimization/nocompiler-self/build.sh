#!/bin/bash
# Build an AArch64 shared library from the C that Lean emitted for NoCompiler's checker modules
# (lean/.lake/build/ir/**.c), with the toolchain's clang and lake's own flags (-O3 -DNDEBUG ...).
# usage: build.sh OUTDIR    (needs a built lean/ tree; AARCH64_LEAN = an aarch64 Lean toolchain
#        directory holding lib/lean/libleanshared.so, for linking and for the qemu tests)
set -euo pipefail
OUT=${1:?outdir}; mkdir -p "$OUT/obj"
HERE=$(cd "$(dirname "$0")" && pwd); LEAN=$(cd "$HERE/../../../lean" && pwd)
T=$(cd "$LEAN" && lean --print-prefix)
A=${AARCH64_LEAN:?set AARCH64_LEAN to an aarch64 Lean toolchain dir}
MODULES=(Machine/Memory/Basic Machine/Word64 Machine/Bytes Rel/Symbolic/Term Rel/Symbolic/Arithmetic/Norm)
objs=()
for m in "${MODULES[@]}"; do
  o="$OUT/obj/$(echo "$m" | tr / _).o"
  "$T/bin/clang" --target=aarch64-unknown-linux-gnu -c -o "$o" "$LEAN/.lake/build/ir/NoCompiler/$m.c" \
    -I "$T/include" -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC \
    -fvisibility=hidden -Wno-unused-command-line-argument --sysroot "$T" -nostdinc -isystem "$T/include/clang" \
    -O3 -DNDEBUG -DLEAN_EXPORTING
  objs+=("$o")
done
zig cc -target aarch64-linux-gnu.2.36 -shared -Wl,--build-id=sha1 -Wl,-z,max-page-size=4096 \
  -Wl,-soname,libncself.so -o "$OUT/libncself.so" "${objs[@]}" "$A/lib/lean/libleanshared.so"
sha256sum "$OUT/libncself.so"
