#!/bin/sh
# Build AprilTag v3.4.5 (pinned) for aarch64-linux-gnu at -O3 (NEON baseline, no -mcpu) with zig cc.
# usage: build.sh [WORK=~/work/apriltag]
set -eu
W=${1:-$HOME/work/apriltag}
TC=$(cd "$(dirname "$0")/toolchain" && pwd)
REV=94be783968e5091bcc9972c72c84fd63efce2935   # tag v3.4.5
[ -d "$W/src" ] || git clone -q --depth 1 --branch v3.4.5 https://github.com/AprilRobotics/apriltag "$W/src"
[ "$(git -C "$W/src" rev-parse HEAD)" = "$REV" ] || { echo "unexpected AprilTag revision" >&2; exit 1; }
mkdir -p "$TC/sysroot-empty"
cmake -S "$W/src" -B "$W/build" -G Ninja -DCMAKE_TOOLCHAIN_FILE="$TC/aarch64-zig.cmake" \
  -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS_RELEASE="-O3 -DNDEBUG" \
  -DBUILD_SHARED_LIBS=ON -DBUILD_EXAMPLES=ON -DBUILD_TESTING=ON -DBUILD_PYTHON_WRAPPER=OFF
cmake --build "$W/build"
sha256sum "$W/build/libapriltag.so"*
