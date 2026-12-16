#!/usr/bin/env python3
"""Bind a GStreamer SIMD loop proof to a pair of actual ELF images."""
import argparse
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("patched", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("--base", type=Path, help="baseline for the single-region in-place check")
    loop = parser.add_mutually_exclusive_group()
    loop.add_argument("--pixels", type=int, choices=(8, 16), default=8)
    loop.add_argument("--pack-rgb", action="store_true", help="bind the sixteen-pixel RGB packing loop")
    loop.add_argument("--pack-bgr", action="store_true", help="bind the sixteen-pixel BGR packing loop")
    loop.add_argument("--pack-bgr-eight", action="store_true", help="bind the eight-pixel BGR packing loop")
    args = parser.parse_args()
    tag, lo, hi = {
        8: ("UnpackBgrEight", "0xa4d00", "0xa4d1c"),
        16: ("UnpackBgrSixteen", "0xa4d8c", "0xa4da8"),
    }[args.pixels]
    entry, pre, tables = "head", "(fun _ => True)", ""
    if args.pack_rgb:
        tag, lo, hi = "PackRgbSixteen", "0xa4bf4", "0xa4c34"
        entry, pre, tables = "entry", "masks", PACK_TABLES.replace("@FORMAT@", "Rgb")
    if args.pack_bgr:
        tag, lo, hi = "PackBgrSixteen", "0xa4e98", "0xa4ed8"
        entry, pre, tables = "entry", "masks", PACK_TABLES.replace("@FORMAT@", "Bgr")
    if args.pack_bgr_eight:
        tag, lo, hi = "PackBgrEight", "0xa4f0c", "0xa4f2c"
        entry = "entry"
    proof_path = Path(__file__).resolve().parents[1] / "lean" / f"{tag}.lean"
    proof = proof_path.read_text()
    proof, end = proof.rsplit(f"end GStreamer.{tag}", 1)
    if end.strip():
        raise ValueError("expected the machine proof to end with its namespace")
    original = json.dumps(str(args.original.resolve(strict=True)))
    patched = json.dumps(str(args.patched.resolve(strict=True)))
    base = json.dumps(str((args.base or args.original).resolve(strict=True)))
    imports = """import NoCompiler.Deployment.Replacement.InPlace.L2
import NoCompiler.ISA.AArch64.Rel.Lemmas
"""
    binding = BINDING.replace("@ORIGINAL@", original).replace("@PATCHED@", patched).replace("@BASE@", base)
    binding = binding.replace("@TAG@", tag).replace("@LO@", lo).replace("@HI@", hi)
    binding = binding.replace("@ENTRY@", entry).replace("@PRE@", pre).replace("@TABLES@", tables)
    args.module.write_text(imports + proof + binding)


PACK_TABLES = """
private def word128 (addr : Nat) : BitVec 128 :=
  (List.range 16).foldl (fun value i =>
    value ||| ((BitVec.ofNat 128 ((imgL.byte (addr + i)).getD 0).toNat) <<< (8 * i))) 0

theorem pack@FORMAT@OriginalTables :
    ELF.Image.parse bytesL = some imgL ∧
    word128 0x31990 = 0x1c1814100c080400ffffffffffffffff#128 ∧
    word128 0x31b10 = 0xffffffffffffffff1c1814100c080400#128 ∧
    word128 0x32040 = 0x1d1915110d090501ffffffffffffffff#128 ∧
    word128 0x31e10 = 0xffffffffffffffff1d1915110d090501#128 ∧
    word128 0x321b0 = 0x1e1a16120e0a0602ffffffffffffffff#128 ∧
    word128 0x31d80 = 0xffffffffffffffff1e1a16120e0a0602#128 := by
  exact ⟨parsedL, by native_decide⟩

"""


BINDING = """
open NoCompiler.Deployment

private def bytesL : ByteArray := elf_file @ORIGINAL@
private def bytesR : ByteArray := elf_file @PATCHED@
private def imgL : ELF.Image.Image := (ELF.Image.parse bytesL).getD (ELF.Image.decode ByteArray.empty)
private def imgR : ELF.Image.Image := (ELF.Image.parse bytesR).getD (ELF.Image.decode ByteArray.empty)

private theorem parsedL : ELF.Image.parse bytesL = some imgL :=
  Replacement.InPlace.parse_getD (by native_decide)
private theorem parsedR : ELF.Image.parse bytesR = some imgR :=
  Replacement.InPlace.parse_getD (by native_decide)
private theorem boundL : Binding.rvBind imgL @LO@ codeL = true := by native_decide
private theorem boundR : Binding.rvBind imgR @LO@ codeR = true := by native_decide

@TABLES@theorem deployed_equiv (mL mR : Arm64.Memory)
    (hL : Binding.Holds imgL 0 (ISA.AArch64.Rel.view mL)) (xL : Binding.HoldsExec imgL 0 mL)
    (hR : Binding.Holds imgR 0 (ISA.AArch64.Rel.view mR)) (xR : Binding.HoldsExec imgR 0 mR) :
    ELF.Image.parse bytesL = some imgL ∧ ELF.Image.parse bytesR = some imgR ∧
      codeL.LoadedA mL ∧ codeR.LoadedA mR ∧
      ISA.AArch64.Rel.PartialEquiv codeL block @ENTRY@ codeR block @ENTRY@ @PRE@
        { outs := List.range 32 |>.filterMap (fun r => if hr : r < 32 then some ⟨r, hr⟩ else none)
          zone := 0 } :=
  ⟨parsedL, parsedR, Binding.a64Bind_loaded boundL hL xL (by decide),
    Binding.a64Bind_loaded boundR hR xR (by decide), partialEquiv⟩

private def baseBytes : ByteArray := elf_file @BASE@
private def baseImg : ELF.Image.Image :=
  (ELF.Image.parse baseBytes).getD (ELF.Image.decode ByteArray.empty)

theorem in_place :
    ELF.Image.parse baseBytes = some baseImg ∧
    baseImg.entry = imgR.entry ∧ baseImg.phdrs = imgR.phdrs ∧
    ∀ a, Replacement.InPlace.inRegion @LO@ @HI@ a = false →
      baseImg.byte a = imgR.byte a ∧ baseImg.readable a = imgR.readable a ∧
        baseImg.writable a = imgR.writable a ∧ baseImg.executable a = imgR.executable a :=
  ⟨Replacement.InPlace.parse_getD (by native_decide),
    ELF.Image.Image.sameOutside_sound (by native_decide)⟩

#print axioms deployed_equiv
#print axioms in_place

end GStreamer.@TAG@
"""


if __name__ == "__main__":
    main()
