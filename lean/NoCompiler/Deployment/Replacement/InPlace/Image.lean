import NoCompiler.Deployment.ELF.Image
import NoCompiler.Deployment.Replacement.InPlace.Basic
open NoCompiler.Deployment.ELF.Image

/-!
# In-place replacement (L2) for any parsed ELF image, `ET_DYN` included

`Elf.sameOutside` (`Basic.lean`) compares two files under the Linux loader model, which takes only
`ET_EXEC`. A shared library (`ET_DYN`) is bound through its file image (`ELF.Image`, `Binding.Holds`
at the load base the dynamic loader chose). `Image.sameOutside L R lo hi` checks, on that view:

* the same ELF header (its first 64 bytes: class, type, machine, entry, program header table place),
* the same program headers (every `PT_LOAD`, `PT_DYNAMIC`, … with its offsets, addresses, sizes,
  flags),
* the same file size,
* the same file byte behind every link-time address of every `PT_LOAD` outside `[lo, hi)`.

`Image.sameOutside_sound`: outside `[lo, hi)` the two images give the same byte and the same
permissions at every link-time address. What the dynamic loader then does (relocation, the load
base) reads only those headers and loaded bytes, so it is the same for both files outside the
region; the theorem does not model it (the `Holds` hypothesis of the binding stays).
-/
namespace NoCompiler.Deployment.ELF.Image
open NoCompiler.Deployment.Replacement.InPlace

def Image.sameOutside (L R : Image) (lo hi : Nat) : Bool :=
  L.bytes.data.toList.take 64 == R.bytes.data.toList.take 64 &&
  L.entry == R.entry && L.phdrs == R.phdrs && L.bytes.size == R.bytes.size &&
  L.loads.all fun p =>
    agreeFrom lo hi (L.bytes.data.toList.drop p.offset) (R.bytes.data.toList.drop p.offset)
      p.vaddr p.filesz

theorem Image.sameOutside_sound {L R : Image} {lo hi : Nat} (ok : L.sameOutside R lo hi = true) :
    L.entry = R.entry ∧ L.phdrs = R.phdrs ∧
    ∀ a : Nat, inRegion lo hi a = false →
      L.byte a = R.byte a ∧ L.readable a = R.readable a ∧ L.writable a = R.writable a ∧
        L.executable a = R.executable a := by
  simp only [Image.sameOutside, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨-, he⟩, hp⟩, -⟩, hall⟩ := ok
  have hloads : L.loads = R.loads := by simp only [Image.loads, hp]
  have hat : ∀ a, L.segmentAt a = R.segmentAt a := by
    intro a; simp only [Image.segmentAt, hloads]
  refine ⟨he, hp, fun a ha => ⟨?_, ?_, ?_, ?_⟩⟩
  · cases hs : L.segmentAt a with
    | none =>
      have hr : R.segmentAt a = none := (hat a) ▸ hs
      simp only [Image.byte, hs, hr, Option.map_none]
    | some p =>
      have hr : R.segmentAt a = some p := (hat a) ▸ hs
      have hmem : p ∈ L.loads := List.mem_of_find?_eq_some hs
      have hc := List.find?_some hs
      simp only [Phdr.contains, decide_eq_true_eq] at hc
      simp only [Image.byte, hs, hr, Option.map_some]
      by_cases hf : a < p.vaddr + p.filesz
      · simp only [hf, ↓reduceIte]
        have k := agreeFrom_sound (hall p hmem) (a - p.vaddr) (by omega)
        have hx : p.vaddr + (a - p.vaddr) = a := by omega
        rw [hx, ha] at k
        rcases k with k | k
        · exact absurd k (by decide)
        · have hd : L.bytes.data[p.offset + (a - p.vaddr)]? = R.bytes.data[p.offset + (a - p.vaddr)]? := by
            simpa [← Array.getElem?_toList, List.getElem?_drop] using k
          rw [byteAt_eq, byteAt_eq, hd]
      · simp only [hf, ↓reduceIte]
  · simp only [Image.readable, hat a]
  · simp only [Image.writable, hat a]
  · simp only [Image.executable, hat a]

end NoCompiler.Deployment.ELF.Image
