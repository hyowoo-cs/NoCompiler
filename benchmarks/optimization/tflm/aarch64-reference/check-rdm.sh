#!/bin/bash
# Usage: check-rdm.sh REFERENCE.so PATCHED.so
# Keep the generated Lean function theorem alongside the benchmark images.
set -euo pipefail
reference=$(realpath "$1")
image=$(realpath "$2")
output=$(dirname "$image")/Lifted.lean
python=${RDM_PYTHON:-python3}
dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
echo "a0af7f023ea2d75273393410b04b9698eac912e9f2f8c61b60c7961dceb233a2  $image" | sha256sum -c -
llvm-objcopy --dump-section .text="$work/code" "$image" "$work/copy.so"
"$python" - "$work/code" "$dir/Rdm.lean" <<'PY'
import pathlib, re, struct, sys
code = pathlib.Path(sys.argv[1]).read_bytes()
proof = pathlib.Path(sys.argv[2]).read_text()
for name, length, offsets in [
    ("runThree", 3, [0x10404, 0x10434, 0x1045c]),
    ("runBranch", 1, [0x10410, 0x10440, 0x10468]),
    ("runFive", 5, [0x10414, 0x10444, 0x1046c]),
]:
    blocks = re.findall(r"\(" + name + r" s ((?:0x[0-9a-f]+ *)+)\)", proof)
    if len(blocks) != len(offsets):
        sys.exit(f"missing {name} blocks")
    for line, addr in zip(blocks, offsets):
        words = tuple(int(w, 16) for w in line.split())
        if words != struct.unpack_from(f"<{length}I", code, addr - 0x103a0):
            sys.exit(f"proof and image disagree at {addr:#x}")
PY
"$python" -B "$dir/function.py" "$reference" "$image" "$work/Lifted.lean"
cd "$dir/../../../../lean"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
for module in Arithmetic Rdm Function; do
    lean -R "$dir" -o "$work/$module.olean" "$dir/$module.lean"
done
lean "$work/Lifted.lean"
cp "$work/Lifted.lean" "$output"
echo "Checked baseline_add under the Linux AArch64 call contract. Lean source: $output"
