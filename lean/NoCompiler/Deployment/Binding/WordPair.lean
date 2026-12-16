import NoCompiler.Deployment.Binding.ObjectCode

/-! Fetch facts for an unchanged fixed-width prefix and two appended words. -/
namespace NoCompiler.Deployment.Binding.WordPair

open NoCompiler

def address (base : Word) (count : Nat) : Word := base + BitVec.ofNat 64 (count * 4)

def domain (base : Word) (count : Nat) : Dom :=
  [(base, count * 4), (address base count, 1), (address base count + 4, 1)]

def image (base : Word) (words : Array (BitVec 32)) (first second : BitVec 32) : Code :=
  ⟨base, (words.push first).push second⟩

theorem offset (base : Word) (n : Nat) (fit : n < 2^64) :
    (base + BitVec.ofNat 64 n - base).toNat = n := by
  have h : base + BitVec.ofNat 64 n - base = BitVec.ofNat 64 n := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

theorem offsetNext (base : Word) (count : Nat) (fit : count * 4 + 4 < 2^64) :
    (address base count + 4 - base).toNat = count * 4 + 4 := by
  have h : address base count + 4 = base + BitVec.ofNat 64 (count * 4 + 4) := by
    unfold address
    rw [BitVec.ofNat_add]
    bv_omega
  rw [h, offset _ _ fit]

theorem point (base pc : Word) : (pc - base).toNat < 1 ↔ pc = base := by
  constructor
  · intro h
    have zero : (pc - base).toNat = 0 := by omega
    have bits : pc - base = 0 := BitVec.eq_of_toNat_eq zero
    bv_omega
  · intro h
    simp [h]

theorem prefixFetch {base pc : Word} {words : Array (BitVec 32)} {first second : BitVec 32}
    (inside : (pc - base).toNat < words.size * 4) :
    (⟨base, words⟩ : Code).fetch pc = (image base words first second).fetch pc := by
  unfold Code.fetch image
  dsimp only
  split
  · rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
      Array.getElem?_push, ite_eq_right (by omega)]
  · rfl

theorem firstFetch {base : Word} {words : Array (BitVec 32)} {first second : BitVec 32}
    (fit : words.size * 4 < 2^64) :
    (image base words first second).fetch (address base words.size) = some first := by
  have exactOffset : (address base words.size - base).toNat = words.size * 4 := offset base _ fit
  simp [Code.fetch, image, exactOffset, Array.getElem?_push]

theorem secondFetch {base : Word} {words : Array (BitVec 32)} {first second : BitVec 32}
    (fit : words.size * 4 + 4 < 2^64) :
    (image base words first second).fetch (address base words.size + 4) = some second := by
  unfold Code.fetch image
  dsimp only
  rw [offsetNext base _ fit]
  have remainder : (words.size * 4 + 4) % 4 = 0 := by omega
  have index : (words.size * 4 + 4) / 4 = words.size + 1 := by omega
  simp only [remainder, index, ite_true]
  rw [show words.size + 1 = (words.push first).size by simp]
  exact Array.getElem?_push_size

end NoCompiler.Deployment.Binding.WordPair
