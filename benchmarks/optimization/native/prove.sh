#!/bin/bash
# Replay the three replacements selected after native timing.
set -euo pipefail
cd "$(dirname "$0")"/..
nc=${NOCOMPILER:-../../target/release/nocompiler}
# Ubuntu can install LLVM under a versioned directory. Rust also ships LLD.
if command -v llvm-config-18 >/dev/null; then
    PATH="$PATH:$(llvm-config-18 --bindir)"
fi
if ! command -v ld.lld >/dev/null && command -v rustc >/dev/null; then
    PATH="$PATH:$(rustc --print sysroot)/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld"
fi
prove() {
    "$nc" equiv prove "$@" --infer rust --strategy path
}

native/nav2.sh --prove

prove gstreamer/orig/resample_h_2tap_1u8_lq.s \
    gstreamer/candidates/resample_h_2tap_1u8_lq_indexed.s --target aarch64 \
    --cert gstreamer/certs/resample_h_2tap_1u8_lq_indexed.rel

prove octomap/orig/getAverageChildColor.s octomap/candidates/getAverageChildColor_v6.s \
    --target aarch64 --cert octomap/certs/getAverageChildColor_v6.cert \
    --lemmas octomap/lean/colour_v6.lem
