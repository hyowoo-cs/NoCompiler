#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 - "$d/orig/updateWithMax.s" "$1" "$out/candidate.s" <<'PY'
import sys
from pathlib import Path

source, region, output = map(Path, sys.argv[1:])
original = source.read_text()
start = original.index("    cmp w21, w23")
end = original.index(".LupdateWithMax_c4:")
body = region.read_text().split("region:\n", 1)[1].split("    .size region", 1)[0]
body = body.replace("orig_0xedb74", ".LupdateWithMax_c4")
output.write_text((original[:start] + body + original[end:]).replace("updateWithMax", "candidate"))
PY
zig cc -target aarch64-linux-musl -static -O2 "$d/harness/merge_neon_diff.c" \
    "$d/orig/updateWithMax.s" "$out/candidate.s" -o "$out/diff"
if [ "${MERGE_PROFILE:-0}" = 1 ]; then
    python3 "$d/../tflm/scripts/qprof.py" -- "$out/diff" --profile >"$out/profile"
    cat "$out/profile"
    grep -Fxq 'exit: 0' "$out/profile"
else
    qemu-aarch64-static "$out/diff"
fi
