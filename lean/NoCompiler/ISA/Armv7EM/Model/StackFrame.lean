import NoCompiler.ISA.Armv7EM.Model.Frame

namespace NoCompiler.ISA.Armv7EM

/-- Recover an arbitrary register from a multiple-register store, even
when the saved block straddles address zero. -/
theorem storeRegs_word (m : Addr32 → Byte) (a : Addr32) (s : State)
    (rs : List Reg4) (j : Nat) (idx : j < rs.length) (fits : 4 * rs.length ≤ 2^32) :
    read32 (storeRegs m a s rs) (a + BitVec.ofNat 32 (4*j)) = s.reg rs[j] := by
  induction rs generalizing m a j with
  | nil => simp at idx
  | cons r rs ih =>
    simp only [List.length_cons] at fits idx
    cases j with
    | succ j =>
      simp only [storeRegs,List.getElem_cons_succ]
      rw [show a + BitVec.ofNat 32 (4*(j+1)) = a + 4#32 + BitVec.ofNat 32 (4*j) by bv_omega]
      exact ih _ _ _ (by omega) (by omega)
    | zero =>
      let Q : Perm32 := ⟨[],[⟨a+4,4*rs.length⟩]⟩
      let w := writeLE m a (s.reg r).toNat 4
      have fr : Frame Q w (storeRegs w (a+4) s rs) := by
        apply storeRegs_frame
        intro i hi
        refine ⟨_,List.mem_singleton_self _,?_⟩
        simp [Machine.Region.mem]
        bv_omega
      have sep : separatesWords Q [a] = true := by
        simp [separatesWords,Machine.separatesBytes,Q,List.all_eq_true]
        intro i hi
        bv_omega
      simp [storeRegs]
      refine (fr.word sep (by simp)).trans ?_
      unfold w read32
      rw [readLE_writeLE_same _ _ _ (by decide), Nat.mod_eq_of_lt (s.reg r).isLt]
      simp

/-- Saved values survive any intervening code with a disjoint write frame. -/
theorem Frame.savedReg {P : Perm32} {m m' : Addr32 → Byte} {a : Addr32} {s : State}
    {rs : List Reg4} (fr : Frame P (storeRegs m a s rs) m') (j : Nat)
    (idx : j < rs.length) (fits : 4 * rs.length ≤ 2^32)
    (sep : separatesWords P [a + BitVec.ofNat 32 (4*j)] = true) :
    read32 m' (a + BitVec.ofNat 32 (4*j)) = s.reg rs[j] :=
  (fr.word sep (by simp)).trans (storeRegs_word m a s rs j idx fits)

end NoCompiler.ISA.Armv7EM
