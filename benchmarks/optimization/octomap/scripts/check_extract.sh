#!/bin/bash
# check_extract.sh LIB START OUT.s : OUT.s re-assembles byte-identical to LIB's bytes at virtual address START.
set -euo pipefail
lib=$1; start=$2; s=$3; t=$(mktemp -d)
clang --target=aarch64-linux-gnu -c "$s" -o $t/a.o
llvm-objcopy -O binary -j .text $t/a.o $t/a.bin
n=$(stat -c%s $t/a.bin)
llvm-objcopy -O binary --only-section=.text "$lib" $t/text.bin
tx=$(llvm-readelf -S "$lib" | awk '$2==".text"{print "0x"$4}')
dd if=$t/text.bin of=$t/b.bin bs=1 skip=$(( start - tx )) count=$n status=none
cmp $t/a.bin $t/b.bin && echo "$s: byte-identical ($n bytes at $start)"
rm -rf $t
