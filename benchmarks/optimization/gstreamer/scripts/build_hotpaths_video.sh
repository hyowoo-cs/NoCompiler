#!/bin/bash
# Reproduce the GStreamer 1.28.10 AArch64 video patches and their audit reports.
set -euo pipefail
experimental=0
if [[ ${1:-} == --experimental-simd ]]; then
    experimental=1
    shift
fi
if [[ $# != 2 ]]; then
    echo "Usage: $0 [--experimental-simd] ORIGINAL.so PATCHED.so" >&2
    exit 2
fi
directory=$(cd "$(dirname "$0")/.." && pwd)
original=$(realpath "$1")
patched=$(realpath -m "$2")
proofs="$patched.proofs"
tool=${NOCOMPILER:-nocompiler}
lean_dir=${NOCOMPILER_LEAN_DIR:-"$directory/../../../lean"}
if [[ -e "$patched" ]]; then
    echo "Output already exists: $patched" >&2
    exit 2
fi
mkdir "$proofs"
patches=()
regions=()
certs=()
zones=()
add() {
    zones+=("$1" "$2")
    patches+=("$1" "$2" "$directory/candidates/$3.s")
    regions+=("$4")
    certs+=("$4=$directory/certs/$5.rel")
}
add 0x94f80 112 video_converter_matrix8_table_hoist2 video_converter_matrix8_table matrix8_table
add 0x8d1dc 156 video_chroma_up_h2_u8_share video_chroma_up_h2_u8 chroma_up_h2_u8
add 0xe3260 88 resample_h_2tap_1u8_lq_lerp _backup_video_orc_resample_h_2tap_1u8_lq resample_h_2tap_1u8_lq
add 0x8d288 156 video_chroma_up_h2_u16_share video_chroma_up_h2_u16 chroma_up_h2_u16
add 0xa9d54 308 unpack_I420_10LE_mask unpack_I420_10LE unpack_I420_10LE
add 0xaaaac 288 unpack_I422_10LE_mask unpack_I422_10LE unpack_I422_10LE
add 0xa9f40 32 pack_I420_10LE_strh 0xa9f40:0xa9f60 pack_I420_10LE_strh
add 0xb7044 8 pack_NV12_10LE40_luma_strh 0xb7044:0xb704c pack_NV12_10LE40_luma_strh
add 0xb70e4 8 pack_NV12_10LE40_chroma0_strh 0xb70e4:0xb70ec pack_NV12_10LE40_chroma0_strh
add 0xb6f10 8 unpack_NV12_10LE40_stores 0xb6f10:0xb6f18 unpack_NV12_10LE40_stores
add 0xaf828 32 pack_P010_10LE_strh 0xaf828:0xaf848 pack_P010_10LE_strh
add 0xaf3ac 16 unpack_P010_10LE_stores 0xaf3ac:0xaf3bc unpack_P010_10LE_stores
add 0xa6560 16 unpack_v210_stores 0xa6560:0xa6570 unpack_v210_stores
add 0xa6884 12 pack_v210_strh 0xa6884:0xa6890 pack_v210_strh
add 0xa7b2c 40 unpack_GRAY16_LE_scalar_postindex 0xa7b2c:0xa7b54 unpack_GRAY16_LE_scalar_postindex
add 0xa4e28 44 pack_BGR_scalar_postindex 0xa4e28:0xa4e54 pack_BGR_scalar_postindex
add 0xa4d48 48 unpack_BGR_scalar_postindex 0xa4d48:0xa4d78 unpack_BGR_scalar_postindex

base="$proofs/video-17.so"
python3 "$directory/scripts/patch.py" "$original" "$base" "${patches[@]}"
(
    IFS=,
    "$tool" equiv prove "$original" "$base" --in-place --strategy path --infer rust \
        --function "${regions[*]}" --cert "${certs[*]}" --keep "$proofs/regions" > "$proofs/regions.json"
)

experimental_patches=()
add_experiment() {
    zones+=("$1" "$2")
    experimental_patches+=("$1" "$2" "$directory/candidates/$3.s")
}
if (( experimental )); then
    mkdir "$proofs/experimental"
    add_experiment 0xa4d00 0x1c unpack_BGR_8
    add_experiment 0xa4d8c 0x1c unpack_BGR_16
    add_experiment 0xa4bf4 0x40 pack_RGB_ld4
    add_experiment 0xa4e98 0x40 pack_BGR_ld4
    add_experiment 0xa4f0c 0x20 pack_BGR_ld4_eight
    next="$proofs/experimental/video-22.so"
    python3 "$directory/scripts/patch.py" "$base" "$next" "${experimental_patches[@]}"
    base=$next
fi
# Bind the original and final ELFs directly outside the selected windows.
python3 - "$original" "$base" "$proofs/Combined.lean" "${zones[@]}" <<'PYTHON'
import json
import sys
from pathlib import Path

original, final, output, *zones = sys.argv[1:]
ranges = [(int(lo, 0), int(lo, 0) + int(size, 0))
          for lo, size in zip(zones[::2], zones[1::2])]
regions = ", ".join(f"({lo:#x}, {hi:#x})" for lo, hi in ranges)
Path(output).write_text(f"""import NoCompiler.Deployment.ELF.FilePath
import NoCompiler.Deployment.ELF.ImageZones

namespace GStreamer.Combined
open NoCompiler.Deployment
open ELF.Image
theorem imagesInPlace :
    let originalBytes := elf_file {json.dumps(original)}
    let finalBytes := elf_file {json.dumps(final)}
    let original := decode originalBytes
    let final := decode finalBytes
    let regions : List (Nat × Nat) := [{regions}]
    parse originalBytes = some original ∧ parse finalBytes = some final ∧
    original.entry = final.entry ∧ original.phdrs = final.phdrs ∧
    ∀ a, inZ regions a = false →
      original.byte a = final.byte a ∧ original.readable a = final.readable a ∧
      original.writable a = final.writable a ∧ original.executable a = final.executable a :=
  ⟨by unfold parse; rw [if_pos (by native_decide)],
    by unfold parse; rw [if_pos (by native_decide)],
    Image.sameOutsideZ_inPlace (by native_decide)⟩
end GStreamer.Combined
""")
PYTHON
"$tool" proof check "$proofs/Combined.lean" --lean-dir "$lean_dir" \
    --theorem GStreamer.Combined.imagesInPlace --mem 6G --timeout 300 \
    > "$proofs/Combined.json" 2> "$proofs/Combined.log"
python3 - "$proofs" "$experimental" "${regions[@]}" -- "${experimental_patches[@]}" <<'PYTHON'
import json
import sys
from pathlib import Path

directory = Path(sys.argv[1])
experimental = sys.argv[2] == "1"
separator = sys.argv.index("--", 3)
expected_regions = sys.argv[3:separator]
patches = sys.argv[separator + 1:]
if len(patches) != (15 if experimental else 0):
    raise SystemExit("unexpected GStreamer experimental patch arguments")
linked = json.loads((directory / "regions.json").read_text())
regions = linked["functions"]
if linked["status"] not in ("region-proved", "verified-l2", "proved") or len(expected_regions) != 17 or (
    [region["function"] for region in regions] != expected_regions
) or any(
    region["status"] != "verified-l2" or region["theorem"] != "RelCheck.deployed_equiv"
    for region in regions
):
    raise SystemExit("the linked checker did not verify the 17 expected L2 regions")

proof = json.loads((directory / "Combined.json").read_text())
audit = proof["details"]["audit"]
if (proof["status"] != "proved" or proof["proof"]["theorem"] != "GStreamer.Combined.imagesInPlace"
    or audit["violations"] or audit["statement_deps"] or audit.get("invalid_native_axioms")):
    raise SystemExit("the final ELF layout audit did not pass")

experiments = [
    {
        "classification": "experimental-only",
        "region": [hex(int(start, 0)), hex(int(start, 0) + int(size, 0))],
        "candidate": Path(candidate).name,
    }
    for start, size, candidate in zip(patches[::3], patches[1::3], patches[2::3])
]

manifest = {
    "status": "artifact-checked",
    "linked_regions": len(regions),
    "artifact_classification": "experimental-only" if experimental else "linked-l2",
    "experimental_regions": experiments,
    "fixed_contract_verifications": 0,
    "redistribution_verified": False,
}
(directory / "manifest.json").write_text(json.dumps(manifest) + "\n")
PYTHON
ln "$base" "$patched"
sha256sum "$patched"
