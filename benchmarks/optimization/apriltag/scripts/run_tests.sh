#!/bin/sh
# run_tests.sh [LIBDIR] : AprilTag's test_detection (3 images, ctest's cases) + apriltag_demo on the
# benchmark images under qemu-aarch64-static, against libapriltag.so.3 in LIBDIR (default: the build).
# Prints detections; compare the outputs of two LIBDIRs with diff.
set -eu
W=${WORK:-$HOME/work/apriltag}
LIB=${1:-$W/build}
SYS=${SYSROOT:-$HOME/work/opencv/sysroot}
q() { qemu-aarch64-static -L "$SYS" -E LD_LIBRARY_PATH="$LIB" "$@"; }
cd "$W/src/test"
fail=0
for i in 33369213973_9d9bb4cc96_c 34085369442_304b6bafd9_c 34139872896_defdb2f8d9_c; do
  if q "$W/build/test/test_detection" "data/$i" >/dev/null 2>&1; then echo "test_detection $i: PASS"; else echo "test_detection $i: FAIL"; fail=1; fi
done
for img in "$W"/img/*.pnm; do
  for fam in tag36h11 tagStandard41h12; do
    echo "== apriltag_demo -f $fam $(basename "$img")"
    q "$W/build/apriltag_demo" -f $fam "$img" | grep -E "detection|^ *[0-9]+ +[0-9]" | sed 's/  *[0-9.]*ms//g'
  done
done
exit $fail
