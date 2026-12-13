#!/bin/sh
# Cross-build (aarch64-linux-gnu, zig cc, -O2 = meson's debugoptimized optimisation, no debug info) of the
# minimum needed for libgstvideo: glib 2.86.5, orc 0.4.44, gstreamer 1.28.10 (core), gst-plugins-base
# 1.28.10 (default options except docs/tests/examples/introspection/plugins needing external libs off).
# usage: build.sh [STEP...]   steps: glib orc gst base   (default all) ; WORK=~/work/gstreamer
set -eu
W=${WORK:-$HOME/work/gstreamer}
TC=$(cd "$(dirname "$0")" && pwd)
SYS=${SYSROOT:-$HOME/work/opencv/sysroot}
P=$W/prefix
mkdir -p "$P" "$W/build"
sed -e "s|@TC@|$TC|g" -e "s|@SYS@|$SYS|g" -e "s|@PREFIX@|$P|g" "$TC/cross-aarch64.ini.in" > "$W/cross.ini"
fetch() { [ -f "$W/dl/$2" ] || curl -sfo "$W/dl/$2" "$1/$2"; echo "$3  $W/dl/$2" | sha256sum -c --quiet; [ -d "$W/${2%.tar.xz}" ] || tar -C "$W" -xf "$W/dl/$2"; }
mkdir -p "$W/dl"
COMMON="--cross-file $W/cross.ini --prefix $P --libdir lib -Doptimization=2 -Ddebug=false -Ddefault_library=shared --wrap-mode=default"
b() { name=$1; src=$2; shift 2; meson setup "$W/build/$name" "$W/$src" $COMMON "$@" && ninja -C "$W/build/$name" install >/dev/null; }
steps=${*:-glib orc gst base}
# glib's python tools (mkenums, genmarshal) are needed on the build machine; the prefix's bin is aarch64
mkdir -p "$W/hostbin"; for t in glib-mkenums glib-genmarshal; do [ -f "$P/bin/$t" ] && ln -sf "$P/bin/$t" "$W/hostbin/$t"; done
export PATH="$W/hostbin:$PATH"
for s in $steps; do case $s in
glib) fetch https://download.gnome.org/sources/glib/2.86 glib-2.86.5.tar.xz ce85a947bb8b3c0204dbeff79aec39bcb46371c6fafb64ba5b8726c71e038d5f
  b glib glib-2.86.5 -Dtests=false -Dintrospection=disabled -Dlibmount=disabled -Dselinux=disabled -Dxattr=false \
    -Dnls=disabled -Ddocumentation=false -Dman-pages=disabled -Dsysprof=disabled -Dlibelf=disabled ;;
orc) fetch https://gstreamer.freedesktop.org/src/orc orc-0.4.44.tar.xz 4aeb97aea2b58224029dc2b23d7d064cfa990cb4fb8c4da440bcbe9c95bc5d2d
  b orc orc-0.4.44 -Dhotdoc=disabled -Dtests=disabled -Dbenchmarks=disabled -Dexamples=disabled ;;
gst) fetch https://gstreamer.freedesktop.org/src/gstreamer gstreamer-1.28.10.tar.xz 041320e1889a998af84084546dbc4028d977727c4b9e247e67b6716dc0e597f8
  b gst gstreamer-1.28.10 -Dtests=disabled -Dexamples=disabled -Dbenchmarks=disabled -Ddoc=disabled -Dintrospection=disabled \
    -Dnls=disabled -Dlibunwind=disabled -Dlibdw=disabled -Dbash-completion=disabled -Dptp-helper=disabled -Dtools=enabled ;;
base) fetch https://gstreamer.freedesktop.org/src/gst-plugins-base gst-plugins-base-1.28.10.tar.xz b8794b37bf24ab961444a32e4584d80718ef46f6172b5894a1cff472703520ab
  b base gst-plugins-base-1.28.10 -Dauto_features=disabled -Dorc=enabled -Dvideoconvertscale=enabled -Dvideotestsrc=enabled \
    -Dapp=enabled -Dtests=disabled -Dexamples=disabled -Ddoc=disabled -Dintrospection=disabled -Dnls=disabled ;;
esac; done
sha256sum "$P"/lib/libgstvideo-1.0.so.0.* 2>/dev/null || true
