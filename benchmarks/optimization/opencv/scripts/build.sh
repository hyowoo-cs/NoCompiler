#!/bin/bash
# Reproducible OpenCV 4.12.0 (commit 49486f61fb25722cbcf586b7f4320921d46fb38e) AArch64 build:
# zig 0.16.0 (clang) -target aarch64-linux-gnu.2.28, -O3, NEON baseline (armv8-a), shared libs,
# modules core+imgproc+features2d (+ts, imgcodecs/highgui pulled in by the tests); HALs (KleidiCV, carotene),
# IPP, OpenCL, TBB, OpenMP off. Run binaries with run.sh (qemu-aarch64-static + glibc 2.36 loader).
# Needs: zig 0.16.0, cmake >= 3.x (pip install --user cmake), ninja, git, qemu-aarch64-static.
set -euo pipefail
W=$HOME/work/opencv
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p $W/tools/sysroot-empty && cp "$HERE"/toolchain/* $W/tools/
[ -d $W/src ] || git clone --depth 1 --branch 4.12.0 https://github.com/opencv/opencv.git $W/src
if [ ! -d $W/extra ]; then   # testdata only (opencv_extra 4.12.0 = b6db059e9b80072d80d009d2ab344f8606a8e964), ~40 MB
  git clone --depth 1 --branch 4.12.0 --filter=blob:none --sparse https://github.com/opencv/opencv_extra.git $W/extra
  git -C $W/extra sparse-checkout set testdata/shared testdata/cv/shared testdata/cv/imgproc testdata/cv/cvtcolor
fi
# qemu loader: Debian glibc 2.36 aarch64 libs (ld-linux-aarch64.so.1 libc libm libpthread libdl librt libgcc_s)
# in $W/sysroot/lib; set SYSROOT_SRC to a directory holding them.
if [ ! -e $W/sysroot/lib/ld-linux-aarch64.so.1 ]; then
  mkdir -p $W/sysroot/lib
  for f in ld-linux-aarch64.so.1 libc.so.6 libm.so.6 libpthread.so.0 libdl.so.2 librt.so.1 libgcc_s.so.1; do
    cp -L "${SYSROOT_SRC:?set SYSROOT_SRC}/$f" $W/sysroot/lib/; done
fi
cmake -S $W/src -B $W/build -G Ninja \
  -DCMAKE_TOOLCHAIN_FILE=$W/tools/aarch64-zig.cmake \
  -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_FLAGS_RELEASE="-O3 -DNDEBUG" -DCMAKE_CXX_FLAGS_RELEASE="-O3 -DNDEBUG" \
  -DBUILD_SHARED_LIBS=ON \
  -DBUILD_LIST=core,imgproc,features2d,ts \
  -DBUILD_TESTS=ON -DBUILD_PERF_TESTS=ON -DBUILD_EXAMPLES=OFF -DBUILD_opencv_apps=OFF \
  -DBUILD_DOCS=OFF -DBUILD_JAVA=OFF -DBUILD_opencv_python3=OFF -DBUILD_opencv_python2=OFF \
  -DWITH_IPP=OFF -DWITH_OPENCL=OFF -DWITH_TBB=OFF -DWITH_OPENMP=OFF -DWITH_PTHREADS_PF=OFF \
  -DWITH_GTK=OFF -DWITH_QT=OFF -DWITH_FFMPEG=OFF -DWITH_GSTREAMER=OFF -DWITH_V4L=OFF \
  -DWITH_1394=OFF -DWITH_JPEG=ON -DBUILD_JPEG=ON -DWITH_PNG=ON -DBUILD_PNG=ON -DWITH_TIFF=OFF -DWITH_WEBP=OFF -DWITH_OPENJPEG=OFF \
  -DWITH_JASPER=OFF -DWITH_OPENEXR=OFF -DWITH_IMGCODEC_HDR=OFF -DWITH_LAPACK=OFF -DWITH_EIGEN=OFF \
  -DBUILD_ZLIB=ON -DWITH_ITT=OFF -DWITH_PROTOBUF=OFF -DWITH_CAROTENE=OFF -DWITH_KLEIDICV=OFF -DWITH_ADE=OFF \
  -DWITH_VA=OFF -DWITH_OPENVX=OFF -DWITH_HAL_RVV=OFF -DWITH_FASTCV=OFF \
  -DCV_DISABLE_OPTIMIZATION=OFF -DCPU_BASELINE=NEON -DCPU_DISPATCH= \
  -DOPENCV_ENABLE_NONFREE=OFF -DENABLE_PRECOMPILED_HEADERS=OFF \
  -DCMAKE_LINK_DEPENDS_USE_LINKER=OFF -DCMAKE_INSTALL_PREFIX=$W/install
ninja -C $W/build -j${JOBS:-12} opencv_core opencv_imgproc opencv_features2d opencv_test_imgproc opencv_perf_imgproc
