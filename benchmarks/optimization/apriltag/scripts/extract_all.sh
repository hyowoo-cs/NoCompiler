#!/bin/sh
# Regenerate orig/*.s (byte-identical re-assemblable originals) from the pinned build.
set -eu
cd "$(dirname "$0")/.."
LIB=${1:-$HOME/work/apriltag/build/libapriltag.so.3.4.5}
mkdir -p orig
while read -r name va size; do
  python3 scripts/extract.py "$LIB" "$va" "$size" "$name" > "orig/$name.s"
  printf '%s: ' "$name"; scripts/check_extract.sh "$LIB" "$va" "$size" "orig/$name.s"
done <<'K'
do_minmax_task 0x23b5c 0x1cc
K
