#!/bin/bash
# Run OctoMap's CTest suite under qemu-aarch64-static (glibc 2.36 loader from ~/work/opencv/sysroot).
# LIBDIR=/path/with/patched/liboctomap.so to test a patched library (preloaded before the build rpath).
W=$HOME/work/octomap
export QEMU_LD_PREFIX=$HOME/work/opencv/sysroot
[ -n "${LIBDIR:-}" ] && export QEMU_SET_ENV=LD_LIBRARY_PATH=$LIBDIR
cd $W/build && exec ctest --output-on-failure "$@"
