#!/bin/sh
# fetch.sh: the official ROS 2 Jazzy arm64 package of nav2_costmap_2d (no install, no ROS runtime), pinned,
# extracted under $WORK (default ~/work/nav2): x/opt/ros/jazzy/lib/libnav2_costmap_2d_core.so, liblayers.so.
set -eu
W=${WORK:-$HOME/work/nav2}
V=1.3.14-1noble.20261106.010725
SHA=340bd9e37effbb6dc9d494ce1afa93a9f5b555274a99b5b7ef145ba379b12060
case ${1:-} in
    --native)
        V=1.3.14-1noble.20261213.053003
        SHA=6c463857842ac37aa2ceaa8572389ee42d2470f003bb43da1543b4c392108e4e
        W=$W/$V ;;
    "") ;;
    *) echo "usage: $0 [--native]" >&2; exit 2 ;;
esac
DEB=ros-jazzy-nav2-costmap-2d_${V}_arm64.deb
mkdir -p "$W/dl" "$W/x"
cd "$W/dl"
if [ ! -f "$DEB" ]; then
    url=ros2/ubuntu/pool/main/r/ros-jazzy-nav2-costmap-2d/$DEB
    curl -fsSL "http://packages.ros.org/$url" -o "$DEB.part" ||
        curl -fsSL "https://mirrors.tuna.tsinghua.edu.cn/$url" -o "$DEB.part"
    echo "$SHA  $DEB.part" | sha256sum -c -
    mv "$DEB.part" "$DEB"
fi
echo "$SHA  $DEB" | sha256sum -c -
ar x "$DEB" data.tar.zst
tar --zstd -xf data.tar.zst -C "$W/x"
sha256sum "$W/x/opt/ros/jazzy/lib/libnav2_costmap_2d_core.so" "$W/x/opt/ros/jazzy/lib/liblayers.so"
