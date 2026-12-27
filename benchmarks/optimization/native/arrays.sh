#!/bin/bash
# Usage: arrays.sh {fastcdr|tflm} SOURCE_ROOT WORK_DIR [--prove|--experimental|--rdm]
set -euo pipefail
if (( $# < 3 || $# > 4 )) || [[ ${4:-} != "" && ${4:-} != --prove &&
    ( $1 != tflm || ( ${4:-} != --experimental && ${4:-} != --rdm ) ) ]]; then
    echo "Usage: $0 {fastcdr|tflm} SOURCE_ROOT WORK_DIR [--prove|--experimental|--rdm]" >&2
    exit 2
fi
src=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
cd "$(dirname "$0")"/..
nc=${NOCOMPILER:-../../target/release/nocompiler}
if command -v llvm-config-18 >/dev/null; then
    PATH="$PATH:$(llvm-config-18 --bindir)"
fi
if [[ $1 == tflm ]] && ! command -v ld.lld >/dev/null && command -v rustc >/dev/null; then
    PATH="$PATH:$(rustc +1.95.0 --print sysroot)/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld"
fi
new=$out/patched.so
case "$1" in
fastcdr)
    old=$src/lib/libfastcdr.so
    echo "178ca6f472aeaf7b2eede1082a9284ec87f8b90e98eec6b1b281252176a0fb39  $old" | sha256sum -c -
    python3 gstreamer/scripts/patch.py "$old" "$new" \
        0xbdc4 0x2c fastcdr/candidates/serialize_i16_cursor_once.s \
        0x10a00 0x54 fastcdr/candidates/serialize_i32_cursor_once.s \
        0xe35c 0x48 fastcdr/candidates/deserialize_i16_cursor.s \
        0x10e18 0x54 fastcdr/candidates/deserialize_i32_cursor_once.s
    # Rebase only the exit and cutpoint PCs from Jazzy 2.2.8.
    sed 's/0xbca0/0xbdc0/g;s/0xbcd0/0xbdf0/g' fastcdr/certs/serialize_i16_cursor_once.rel > "$out/a.rel"
    sed 's/0x108cc/0x109fc/g;s/0x10924/0x10a54/g' fastcdr/certs/serialize_i32_cursor_once.rel > "$out/b.rel"
    sed 's/0xe274/0xe3a4/g;s/0xe244/0xe374/g' fastcdr/certs/deserialize_i16_cursor_disjoint.rel > "$out/c.rel"
    sed 's/0x10ce4/0x10e14/g;s/0x10d3c/0x10e6c/g' fastcdr/certs/deserialize_i32_cursor_once.rel > "$out/d.rel"
    a=0xbdc4:0xbdf0 b=0x10a00:0x10a54 c=0xe35c:0xe3a4 d=0x10e18:0x10e6c
    regions="$a,$b,$c,$d"
    certs="$a=$out/a.rel,$b=$out/b.rel,$c=$out/c.rel,$d=$out/d.rel"
    ;;
tflm)
    dir=tflm/aarch64-reference
    bash "$dir/build.sh" "$src" "$out"
    old=$out/reference.so
    echo "e91d35be35c5b21395adb1e07ceca2748b1ff7c47fd13024e18870b51e7db32b  $old" | sha256sum -c -
    if [[ ${4:-} == --rdm ]]; then
        { echo '.set VECTOR_RDM, 1'; cat "$dir/candidates/add_rdm.s"; } > "$out/vector.s"
        python3 cmsis-nn/scripts/patch.py "$old" "$new" 0x103a0 476 "$out/vector.s"
        "$dir/check-rdm.sh" "$old" "$new"
    elif [[ ${4:-} == --experimental ]]; then
        echo "Experimental TFLM candidates without an equivalence proof"
        grep -qw asimddp /proc/cpuinfo || { echo "DotProd required"; exit 1; }
        python3 cmsis-nn/scripts/patch.py "$old" "$new" \
            0x103a0 476 "$dir/candidates/add_rdm.s" \
            0x107d0 84 "$dir/candidates/conv_dot.s" \
            0x10e30 72 "$dir/candidates/depthwise_index.s"
    else
        python3 cmsis-nn/scripts/patch.py "$old" "$new" \
            0x10424 84 "$dir/candidates/add_requant_schedule.s" \
            0x10e30 72 "$dir/candidates/depthwise_keep_spill.s"
    fi
    a=0x10424:0x10478 b=0x10e30:0x10e78
    regions="$a,$b"
    certs="$a=$dir/certs/add_requant_schedule.rel,$b=$dir/certs/depthwise_keep_spill.rel"
    ;;
*) exit 2 ;;
esac
sha256sum "$new"
if [[ ${4:-} == --prove ]]; then
    exec "$nc" equiv prove "$old" "$new" --in-place --strategy path --infer rust \
        --function "$regions" --cert "$certs"
fi
args=("$old" "$new")
if [[ $1 == fastcdr ]]; then
    g++ -O3 -shared -fPIC -I"$src/include/fastcdr" native/cdr_api.cc -L"$src/lib" -lfastcdr -o "$out/api.so"
    args+=("$out/api.so")
elif [[ ${4:-} == --experimental ]]; then
    args+=(--experimental)
fi
g++ -O3 -DNDEBUG -I"$src" "native/$1.cc" -ldl -o "$out/time"
exec taskset -c "${CPU:-4}" "$out/time" "${args[@]}"
