#!/bin/sh
# check_extract.sh LIB VA SIZE FILE.s : the re-assembled .s has exactly the library's bytes at VA.
set -eu
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
clang --target=aarch64-linux-gnu -c "$4" -o "$t/o.o"
llvm-objcopy -O binary -j .text "$t/o.o" "$t/a.bin"
python3 - "$1" "$2" "$3" "$t/a.bin" <<'PY'
import struct, sys
lib, va, size, f = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0), sys.argv[4]
d = open(lib, "rb").read(); ph, = struct.unpack_from("<Q", d, 0x20); pe, pn = struct.unpack_from("<HH", d, 0x36)
for i in range(pn):
    typ, fl, o, v, pa, fs, ms, al = struct.unpack_from("<IIQQQQQQ", d, ph + i * pe)
    if typ == 1 and v <= va < v + fs: off = va - v + o; break
ok = d[off:off + size] == open(f, "rb").read()
print("byte-identical" if ok else "DIFFERENT"); sys.exit(0 if ok else 1)
PY
