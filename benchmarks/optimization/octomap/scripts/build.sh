#!/bin/bash
# OctoMap v2.0.1 (commit f1370e911f981bdb06934056a4e35ea8d4e926d5) for AArch64 Linux:
# zig 0.16.0 (clang) -target aarch64-linux-gnu.2.28, -O3, NEON baseline (armv8-a), shared liboctomap/liboctomath,
# unit tests on; no octovis / dynamicEDT3D / OpenMP. Toolchain wrappers: scripts/tools (copied to $W/tools).
set -euo pipefail
W=$HOME/work/octomap
mkdir -p $W/tools/sysroot-empty && cp "$(dirname "$0")"/tools/* $W/tools/
[ -d $W/src ] || git clone -c advice.detachedHead=false --depth 1 --branch v2.0.1 https://github.com/OctoMap/octomap.git $W/src
cmake -S $W/src/octomap -B $W/build -G Ninja \
  -DCMAKE_TOOLCHAIN_FILE=$W/tools/aarch64-zig.cmake -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_FLAGS_RELEASE="-O3 -DNDEBUG" -DCMAKE_CXX_FLAGS_RELEASE="-O3 -DNDEBUG" \
  -DBUILD_SHARED_LIBS=ON -DBUILD_TESTING=ON -DOCTOMAP_USE_OPENMP=OFF \
  -DCMAKE_POLICY_VERSION_MINIMUM=3.5 -DCMAKE_LINK_DEPENDS_USE_LINKER=OFF
ninja -C $W/build -j${JOBS:-12}
