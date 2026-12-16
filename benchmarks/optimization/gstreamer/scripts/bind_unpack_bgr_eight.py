#!/usr/bin/env python3
"""Generate the Lean proof that binds the BGR loop to a pair of actual ELF images."""
import argparse
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("patched", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("--base", type=Path, help="baseline for the single-region in-place check")
    parser.add_argument("--pixels", type=int, choices=(8, 16), default=8)
    args = parser.parse_args()
    tag, lo, hi = {
        8: ("UnpackBgrEight", "0xa4d00", "0xa4d1c"),
        16: ("UnpackBgrSixteen", "0xa4d8c", "0xa4da8"),
    }[args.pixels]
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
    args.module.write_text(imports + proof + binding)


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

theorem deployed_equiv (mL mR : Arm64.Memory)
    (hL : Binding.Holds imgL 0 (ISA.AArch64.Rel.view mL)) (xL : Binding.HoldsExec imgL 0 mL)
    (hR : Binding.Holds imgR 0 (ISA.AArch64.Rel.view mR)) (xR : Binding.HoldsExec imgR 0 mR) :
    ELF.Image.parse bytesL = some imgL ∧ ELF.Image.parse bytesR = some imgR ∧
      codeL.LoadedA mL ∧ codeR.LoadedA mR ∧
      ISA.AArch64.Rel.PartialEquiv codeL block head codeR block head (fun _ => True)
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
