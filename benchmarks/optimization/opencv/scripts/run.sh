#!/bin/bash
# usage: ~/work/opencv/run.sh test|perf [gtest args...]   (LIBDIR=... to use a patched lib dir)
# Runs the AArch64 OpenCV binaries under qemu-aarch64-static with the glibc 2.36 (Debian) loader in ~/work/opencv/sysroot.
W=$HOME/work/opencv; L=${LIBDIR:-$W/build/lib}
which=$1; shift
export OPENCV_TEST_DATA_PATH=${OPENCV_TEST_DATA_PATH:-$W/extra/testdata}
exec qemu-aarch64-static -L $W/sysroot -E LD_LIBRARY_PATH=$L -E OPENCV_TEST_DATA_PATH=$OPENCV_TEST_DATA_PATH $W/build/bin/opencv_${which}_imgproc "$@"
