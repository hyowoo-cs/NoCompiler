#!/bin/sh
# fetch.sh: the official ROS 2 Jazzy arm64 package of nav2_costmap_2d (no install, no ROS runtime), pinned,
# extracted under $WORK (default ~/work/nav2): x/opt/ros/jazzy/lib/libnav2_costmap_2d_core.so, liblayers.so.
set -eu
W=${WORK:-$HOME/work/nav2}
V=1.3.14-1noble.20261106.010725
DEB=ros-jazzy-nav2-costmap-2d_${V}_arm64.deb
SHA=340bd9e37effbb6dc9d494ce1afa93a9f5b555274a99b5b7ef145ba379b12060
mkdir -p "$W/dl" "$W/x"
cd "$W/dl"
[ -f "$DEB" ] || curl -sfLO "http://packages.ros.org/ros2/ubuntu/pool/main/r/ros-jazzy-nav2-costmap-2d/$DEB"
echo "$SHA  $DEB" | sha256sum -c -
ar x "$DEB" data.tar.zst
tar --zstd -xf data.tar.zst -C "$W/x"
sha256sum "$W/x/opt/ros/jazzy/lib/libnav2_costmap_2d_core.so" "$W/x/opt/ros/jazzy/lib/liblayers.so"
