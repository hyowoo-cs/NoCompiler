#!/bin/bash
# Build and prove the combined GStreamer 1.28.10 AArch64 video library.
set -euo pipefail
directory=$(cd "$(dirname "$0")/.." && pwd)
original=$1
patched=$2
patches=()
regions=()
certs=()
add() {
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

python3 "$directory/scripts/patch.py" "$original" "$patched" "${patches[@]}"
IFS=,
"${NOCOMPILER:-nocompiler}" equiv prove "$original" "$patched" --in-place --strategy path --infer rust \
    --function "${regions[*]}" --cert "${certs[*]}"
