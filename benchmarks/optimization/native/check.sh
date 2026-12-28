#!/bin/bash
# Compare on independent inputs, including sparse trees, white colors and partial grids.
set -euo pipefail
cd "$(dirname "$0")"/..
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc=(gcc -O2 -Wall -Wl,-z,noexecstack)

sh nav2/scripts/compose.sh nav2/orig/updateWithMax.s nav2/candidates/updateWithMax_csel.s \
    getSizeInCellsXEv .LupdateWithMax_c4: > "$tmp/csel.s"
for variant in orig csel; do
    merge=nav2/orig/updateWithMax.s
    if [[ $variant == csel ]]; then merge=$tmp/csel.s; fi
    "${cc[@]}" nav2/harness/merge_diff.c "$merge" nav2/orig/updateWith{Addition,MaxWithoutUnknownOverwrite,Overwrite,TrueOverwrite}.s -o "$tmp/merge"
    "$tmp/merge" 2000 > "$tmp/$variant.txt"
done
diff -u "$tmp/orig.txt" "$tmp/csel.txt"
head -1 "$tmp/csel.txt"

sed 's/getAverageChildColor/cand_getAverageChildColor/g' \
    octomap/candidates/getAverageChildColor_v6.s > "$tmp/color.s"
"${cc[@]}" octomap/harness/diff_getAverageChildColor.c octomap/orig/getAverageChildColor.s \
    "$tmp/color.s" -o "$tmp/color"
"$tmp/color" 1000000

sed 's/_backup_video_orc_resample_h_2tap_1u8_lq/indexed/g' \
    gstreamer/candidates/resample_h_2tap_1u8_lq_indexed.s > "$tmp/indexed.s"
"${cc[@]}" native/resample_diff.c gstreamer/orig/resample_h_2tap_1u8_lq.s \
    "$tmp/indexed.s" -o "$tmp/resample"
"$tmp/resample"
