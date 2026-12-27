#!/bin/bash
# Run the actual Jazzy updateWithMax bytes without installing the ROS graph.
set -euo pipefail
cd "$(dirname "$0")"/..
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export WORK=${NAV2_WORK:-$HOME/work/nav2}
sh nav2/scripts/fetch.sh --native
lib=$WORK/1.3.14-1noble.20261213.053003/x/opt/ros/jazzy/lib/libnav2_costmap_2d_core.so
echo "8eba939457d16a18c7e48dc5bc9742e38deedb595dd898a5ac1b2d2f2f0f1899  $lib" | sha256sum -c -
cp "$lib" "$tmp/orig.so"
if command -v llvm-config-18 >/dev/null; then
    PATH="$PATH:$(llvm-config-18 --bindir)"
fi
python3 gstreamer/scripts/patch.py "$tmp/orig.so" "$tmp/new.so" \
    0xedb10 0x64 nav2/candidates/updateWithMax_csel.s
# Compare all 100 baseline loop bytes with the first benchmark.
as nav2/orig/updateWithMax.s -o "$tmp/ref.o"
objcopy -O binary -j .text "$tmp/ref.o" "$tmp/ref.bin"
cmp <(dd if="$tmp/ref.bin" bs=1 skip=96 count=100 status=none) \
    <(dd if="$tmp/orig.so" bs=1 skip=$((0xedb10)) count=100 status=none)
if [[ ${1:-} == --prove ]]; then
    exec_cmd=${NOCOMPILER:-../../target/release/nocompiler}
    "$exec_cmd" equiv prove "$tmp/orig.so" "$tmp/new.so" --function 0xedb10:0xedb74 \
        --in-place --cert nav2/certs/updateWithMax_csel.rel \
        --lemmas nav2/lean/updateWithMax_csel.lem --infer rust --strategy path
else
    gcc -O3 -Wall -Wextra -Wa,-I"$tmp" native/nav2_audit.c native/nav2_bytes.S -o "$tmp/audit"
    bringup=ros-jazzy-nav2-bringup_1.3.14-1noble.20261215.204714_arm64.deb
    mkdir -p "$WORK/dl"
    if [[ ! -f "$WORK/dl/$bringup" ]]; then
        url=ros2/ubuntu/pool/main/r/ros-jazzy-nav2-bringup/$bringup
        curl -fsSL "http://packages.ros.org/$url" -o "$tmp/map.deb" ||
            curl -fsSL "https://mirrors.tuna.tsinghua.edu.cn/$url" -o "$tmp/map.deb"
        cp "$tmp/map.deb" "$WORK/dl/$bringup"
    fi
    echo "78ebad1b56862a29d487fa0fe431ce27c29dd45f60dddf64c816f1ab1353c558  $WORK/dl/$bringup" | sha256sum -c -
    dpkg-deb -x "$WORK/dl/$bringup" "$tmp/bringup"
    cd "$tmp/bringup/opt/ros/jazzy/share/nav2_bringup/maps"
    "$tmp/audit"
fi
