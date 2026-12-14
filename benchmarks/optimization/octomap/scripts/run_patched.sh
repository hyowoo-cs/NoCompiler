#!/bin/bash
# run_patched.sh OUTDIR: OctoMap's CTest suite on a patch_link.py output (patched library + executables),
# under qemu-aarch64-static with the glibc 2.36 loader from ~/work/opencv/sysroot.
set -euo pipefail
d=$(realpath "$1")
cd "$d" && QEMU_LD_PREFIX=$HOME/work/opencv/sysroot QEMU_SET_ENV=LD_LIBRARY_PATH=$d ctest --output-on-failure "${@:2}"
