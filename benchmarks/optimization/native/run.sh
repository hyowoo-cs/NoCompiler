#!/bin/bash
# Native Linux/AArch64. Pin with taskset -c N bash run.sh.
set -euo pipefail
cd "$(dirname "$0")"/..
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pair() {
    local symbol=$1 original=$2 replacement=$3
    # Same entry alignment for both variants. Some originals lack .globl.
    for variant in old new; do
        local file=$original
        if [[ $variant == new ]]; then file=$replacement; fi
        { echo '.text'; echo '.p2align 6'; echo ".globl ${variant}_$symbol"
          sed -E "s/\b${symbol}(_orig)?\b/${variant}_$symbol/g" "$file"
        } > "$tmp/${variant}_$symbol.s"
    done
}
for name in Max MaxWithoutUnknownOverwrite TrueOverwrite Overwrite Addition; do
    f=updateWith$name
    suffix=hoist
    if [[ $name == Max ]]; then suffix=csel; fi
    src=nav2/orig/$f.s
    end=$(grep -E '^\.L.*:$' "$src" | tail -1)
    if [[ $name == TrueOverwrite ]]; then end=.Ledd18:; fi
    sh nav2/scripts/compose.sh "$src" "nav2/candidates/${f}_$suffix.s" getSizeInCellsXEv "$end" > "$tmp/composed"
    pair "$f" "$src" "$tmp/composed"
done
video() {
    pair "${3:-$1}" "gstreamer/orig/$1.s" "gstreamer/candidates/${1}_$2.s"
}
video video_converter_matrix8_table hoist2
video video_chroma_up_h2_u8 share
video video_chroma_up_h2_u16 share
video resample_h_2tap_1u8_lq indexed _backup_video_orc_resample_h_2tap_1u8_lq
video unpack_I420_10LE mask
pair mix_int16_ii native/mix.s gstreamer/candidates/channel_mixer_mix_int16_ii_layout.s
pair do_minmax_task native/tag.s apriltag/candidates/do_minmax_task_tree.s
pair getAverageChildColor octomap/orig/getAverageChildColor.s octomap/candidates/getAverageChildColor_v6.s
gcc -O3 -Wall -Wextra -Wl,-z,noexecstack native/time.c "$tmp"/*.s -o "$tmp/time"
"$tmp/time"
