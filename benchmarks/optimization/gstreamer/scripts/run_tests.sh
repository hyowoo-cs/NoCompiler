#!/bin/sh
# run_tests.sh LIBDIR : under qemu-aarch64-static, against the libraries in LIBDIR (a copy of the prefix's lib/
# with libgstvideo replaced, or the prefix's lib/ itself):
#  1. GStreamer's own unit test tests/check/libs/video.c (67 checks: pack/unpack, color/size convert, …)
#  2. harness/survey.c: 22 conversions (RGB→YUV ones run matrix8_table), FNV hash of each output frame.
# Compare two LIBDIRs' outputs with diff.
set -eu
W=${WORK:-$HOME/work/gstreamer}
LIB=${1:-$W/prefix/lib}
SYS=${SYSROOT:-$HOME/work/opencv/sysroot}
H=$(cd "$(dirname "$0")/../harness" && pwd)
TC=$(cd "$(dirname "$0")" && pwd)
P=$W/prefix
export PKG_CONFIG_LIBDIR=$P/lib/pkgconfig
mkdir -p "$W/check"
[ -f "$W/check/config.h" ] || printf '#define PACKAGE "gst-plugins-base"\n#define VERSION "1.28.10"\n' > "$W/check/config.h"
[ -x "$W/check/video_test" ] || "$TC/zcc" -O2 -I"$W/check" -o "$W/check/video_test" \
  "$W/gst-plugins-base-1.28.10/tests/check/libs/video.c" $(pkg-config --cflags --libs gstreamer-check-1.0 gstreamer-video-1.0 gstreamer-app-1.0) -lm
[ -x "$W/survey" ] || "$TC/zcc" -O2 -o "$W/survey" "$H/survey.c" $(pkg-config --cflags --libs gstreamer-video-1.0)
q() { GST_REGISTRY_FORK=no GST_REGISTRY="$W/check/reg.$$.bin" GST_PLUGIN_SYSTEM_PATH="$P/lib/gstreamer-1.0" \
  CK_DEFAULT_TIMEOUT=600 LD_LIBRARY_PATH="$LIB" qemu-aarch64-static -L "$SYS" "$@"; }
q "$W/check/video_test" 2>&1 | grep -E "^[0-9]+%: Checks|:[EF]:" || true
q "$W/survey" | sed 's/  [0-9.]* ms.*//'
rm -f "$W/check/reg.$$.bin"
