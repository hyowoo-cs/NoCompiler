import NoCompiler.Rel.Symbolic.Agree

/-! # Deciding conditions over at most two loaded bytes by enumeration

`decBytes dec`: `dec`, and when it does not decide a condition `c` whose loads are at most two
one-byte loads (`lbu`), every value `0 … 255` of each: the literals of the path, their load
addresses first rewritten to the loads' addresses where `dec` proves them equal (`canon`), and `c`
assumed true or false, that are closed once the loads are replaced by the values (`substAll`, `closed`)
contradict each other for every choice. Byte arithmetic (vector lanes: `umax`, masks and
selects, wrapping `+1`/`−1`) is then decided as the machine computes it, where the linear search
does not apply. -/
namespace NoCompiler.Rel

namespace Bytes

/-- `t` with the subterms equal to `x` replaced by `v`. -/
def subst (x v : Tm) : Tm → Tm
  | t@(.rop op a b) => if t = x then v else .rop op (subst x v a) (subst x v b)
  | t@(.rwop op a b) => if t = x then v else .rwop op (subst x v a) (subst x v b)
  | t@(.uop op a) => if t = x then v else .uop op (subst x v a)
  | t@(.sh op a n) => if t = x then v else .sh op (subst x v a) n
  | t@(.shw op a n) => if t = x then v else .shw op (subst x v a) n
  | t@(.ld op m a) => if t = x then v else .ld op (subst x v m) (subst x v a)
  | t@(.uf k a b c) => if t = x then v else .uf k (subst x v a) (subst x v b) (subst x v c)
  | t@(.b2w c) => if t = x then v else .b2w (subst x v c)
  | t@(.br op a b) => if t = x then v else .br op (subst x v a) (subst x v b)
  | t@(.bnot c) => if t = x then v else .bnot (subst x v c)
  | t@(.ite c a b) => if t = x then v else .ite (subst x v c) (subst x v a) (subst x v b)
  | t@(.st w m a b) => if t = x then v else .st w (subst x v m) (subst x v a) (subst x v b)
  | t => if t = x then v else t

theorem subst_eval {x v : Tm} {ρ : Env} (h : x.eval ρ = v.eval ρ) :
    ∀ t, (subst x v t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | rop _ _ _ iha ihb | rwop _ _ _ iha ihb | br _ _ _ iha ihb =>
    unfold subst; split
    · subst x; exact h.symm
    · simp only [Tm.eval, iha, ihb]
  | uop _ _ iha | sh _ _ _ iha | shw _ _ _ iha | b2w _ iha | bnot _ iha =>
    unfold subst; split
    · subst x; exact h.symm
    · simp only [Tm.eval, iha]
  | ld _ _ _ ihm iha =>
    unfold subst; split
    · subst x; exact h.symm
    · simp only [Tm.eval, ihm, iha]
  | uf _ _ _ _ iha ihb ihc | st _ _ _ _ iha ihb ihc =>
    unfold subst; split
    · subst x; exact h.symm
    · simp only [Tm.eval, iha, ihb, ihc]
  | ite _ _ _ ihc iha ihb =>
    unfold subst; split
    · subst x; exact h.symm
    · simp only [Tm.eval, ihc, iha, ihb]
  | var _ | hv _ _ | lit _ | blit _ | mvar _ =>
    unfold subst; split
    · subst x; exact h.symm
    · rfl

/-- The replacements in order. -/
def substAll : List (Tm × Tm) → Tm → Tm
  | [], t => t
  | p :: σ, t => substAll σ (subst p.1 p.2 t)

theorem substAll_eval {ρ : Env} :
    ∀ {σ : List (Tm × Tm)}, (∀ p ∈ σ, p.1.eval ρ = p.2.eval ρ) →
      ∀ t, (substAll σ t).eval ρ = t.eval ρ
  | [], _, _ => rfl
  | p :: σ, h, t => by
    simp only [substAll]
    rw [substAll_eval (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      subst_eval (h p List.mem_cons_self)]

/-- No variables, loads or uninterpreted functions: the value does not depend on the valuation. -/
def closed : Tm → Bool
  | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => closed a && closed b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => closed a
  | .ite c a b => closed c && closed a && closed b
  | _ => false

theorem closed_eval {ρ ρ' : Env} : ∀ {t : Tm}, closed t = true → t.eval ρ = t.eval ρ'
  | .lit _, _ | .blit _, _ => rfl
  | .rop _ a b, h | .rwop _ a b, h | .br _ a b, h => by
    simp only [closed, Bool.and_eq_true] at h
    simp only [Tm.eval]; rw [closed_eval (ρ := ρ) (ρ' := ρ') (t := a) h.1,
      closed_eval (ρ := ρ) (ρ' := ρ') (t := b) h.2]
  | .uop _ a, h | .sh _ a _, h | .shw _ a _, h | .b2w a, h | .bnot a, h => by
    simp only [closed] at h
    simp only [Tm.eval]; rw [closed_eval (ρ := ρ) (ρ' := ρ') (t := a) h]
  | .ite c a b, h => by
    simp only [closed, Bool.and_eq_true] at h
    simp only [Tm.eval]; rw [closed_eval (ρ := ρ) (ρ' := ρ') (t := c) h.1.1,
      closed_eval (ρ := ρ) (ρ' := ρ') (t := a) h.1.2, closed_eval (ρ := ρ) (ρ' := ρ') (t := b) h.2]

/-- The one-byte loads of a term (not inside one another). -/
def byteLds : Tm → List Tm
  | t@(.ld .lbu _ _) => [t]
  | .rop _ a b | .rwop _ a b | .br _ a b => byteLds a ++ byteLds b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => byteLds a
  | .ite c a b => byteLds c ++ byteLds a ++ byteLds b
  | _ => []

theorem mem_byteLds : ∀ {t x : Tm}, x ∈ byteLds t → ∃ m a, x = .ld .lbu m a
  | .ld .lbu m a, x, h => by simp only [byteLds, List.mem_singleton] at h; exact ⟨m, a, h⟩
  | .rop _ a b, _, h | .rwop _ a b, _, h | .br _ a b, _, h => by
    simp only [byteLds, List.mem_append] at h
    rcases h with h | h
    · exact mem_byteLds h
    · exact mem_byteLds h
  | .uop _ a, _, h | .sh _ a _, _, h | .shw _ a _, _, h | .b2w a, _, h | .bnot a, _, h => by
    simp only [byteLds] at h; exact mem_byteLds h
  | .ite c a b, _, h => by
    simp only [byteLds, List.mem_append] at h
    rcases h with (h | h) | h
    · exact mem_byteLds h
    · exact mem_byteLds h
    · exact mem_byteLds h
  | .var _, _, h | .hv _ _, _, h | .lit _, _, h | .blit _, _, h | .mvar _, _, h
  | .uf _ _ _ _, _, h | .st _ _ _ _, _, h => by simp [byteLds] at h
  | .ld .lb _ _, _, h | .ld .lh _ _, _, h | .ld .lhu _ _, _, h | .ld .lw _ _, _, h
  | .ld .lwu _ _, _, h | .ld .ld _ _, _, h => by simp [byteLds] at h

/-- Every choice of a byte value for each term. -/
def choices : List Tm → List (List (Tm × Tm))
  | [] => [[]]
  | x :: xs => (List.range 256).flatMap fun n =>
      (choices xs).map ((x, .lit (BitVec.ofNat 64 n)) :: ·)

/-- A valuation where nothing matters (closed terms). -/
def env0 : Env := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩

/-- The closed literals of `L` once the bytes are chosen, false for every choice. -/
def refutes (xs : List Tm) (L : List (Tm × Bool)) : Bool :=
  -- the literals that become closed (whatever the values)
  let L1 := L.filter fun q => closed (substAll (xs.map (·, .lit 0)) q.1)
  (choices xs).all fun σ =>
    L1.any fun q => closed (substAll σ q.1) && (substAll σ q.1).B env0 != q.2

theorem byte_val {m a : Tm} (ρ : Env) :
    (Tm.ld .lbu m a).eval ρ = (Tm.lit (BitVec.ofNat 64 ((Tm.ld .lbu m a).W ρ).toNat)).eval ρ ∧
      ((Tm.ld .lbu m a).W ρ).toNat < 256 := by
  have hlt : readLE (m.M ρ) (a.W ρ) 1 < 256 := by
    have := NoCompiler.Machine.readLE_lt (m.M ρ) (a.W ρ) 1; simpa using this
  have hw : (Tm.ld .lbu m a).W ρ = BitVec.ofNat 64 (readLE (m.M ρ) (a.W ρ) 1) := rfl
  refine ⟨?_, ?_⟩
  · simp only [Tm.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · rw [hw, BitVec.toNat_ofNat]; omega

theorem choices_mem (ρ : Env) :
    ∀ {xs : List Tm}, (∀ x ∈ xs, ∃ m a, x = .ld .lbu m a) →
      xs.map (fun x => (x, Tm.lit (BitVec.ofNat 64 (x.W ρ).toNat))) ∈ choices xs
  | [], _ => by simp [choices]
  | x :: xs, h => by
    obtain ⟨m, a, rfl⟩ := h x List.mem_cons_self
    simp only [choices, List.map_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_, (byte_val ρ).2, _, choices_mem ρ (fun y hy => h y (List.mem_cons_of_mem _ hy)), rfl⟩

theorem refutes_sound {xs : List Tm} (hx : ∀ x ∈ xs, ∃ m a, x = .ld .lbu m a)
    {L : List (Tm × Bool)} (h : refutes xs L = true) (ρ : Env) (hL : ∀ q ∈ L, q.1.B ρ = q.2) :
    False := by
  have hσ := List.all_eq_true.1 h _ (choices_mem ρ hx)
  obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 hσ
  have hqL : q ∈ L := (List.mem_filter.1 hq).1
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  apply hc.2
  have hev : ∀ p ∈ xs.map (fun x => (x, Tm.lit (BitVec.ofNat 64 (x.W ρ).toNat))),
      p.1.eval ρ = p.2.eval ρ := by
    intro p hp
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hp
    obtain ⟨m, a, rfl⟩ := hx x hxm
    exact (byte_val ρ).1
  have e1 := substAll_eval hev q.1
  have e2 := closed_eval (ρ := env0) (ρ' := ρ) hc.1
  show ((substAll _ q.1).eval env0).B = q.2
  rw [e2, e1]; exact hL q hqL

/-- The addresses of loads. -/
def addrs (xs : List Tm) : List Tm := xs.filterMap fun | .ld _ _ a => some a | _ => none

/-- The path with its load addresses rewritten to those of `xs` where `dec` proves them equal. -/
def canonPath (dec : Path → Tm → Option Bool) (P : Path) (xs : List Tm) : Path :=
  P.map fun q => (Reorder.canon dec P (addrs xs) q.1, q.2)

theorem canonPath_holds {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path}
    {ρ : Env} (hP : P.Holds ρ) (xs : List Tm) : (canonPath dec P xs).Holds ρ := by
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
  show (Reorder.canon dec P (addrs xs) q0.1).B ρ = q0.2
  unfold Tm.B; rw [Reorder.canon_eval hd hP]; exact hP q0 hq0

end Bytes

/-- `dec`, else for a condition over at most two one-byte loads the enumeration of their values
    (`Bytes.refutes`) with the condition assumed false (then it holds) or true. -/
def decBytes (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match dec P c with
  | some b => some b
  | none =>
    let xs := (Bytes.byteLds c).eraseDups
    if xs.length ≤ 2 then
      let P' := Bytes.canonPath dec P xs
      if Bytes.refutes xs ((c, false) :: P') then some true
      else if Bytes.refutes xs ((c, true) :: P') then some false
      else none
    else none

theorem decBytes_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) :
    DecSound (decBytes dec) := by
  intro ρ P c b h hP
  have hx : ∀ x ∈ (Bytes.byteLds c).eraseDups, ∃ m a, x = .ld .lbu m a :=
    fun x hx => Bytes.mem_byteLds (List.mem_eraseDups.1 hx)
  have hlits : ∀ v : Bool, Bytes.refutes (Bytes.byteLds c).eraseDups
      ((c, v) :: Bytes.canonPath dec P (Bytes.byteLds c).eraseDups) = true →
      c.B ρ = !v := by
    intro v hr
    cases hc : c.B ρ <;> cases v <;> try rfl
    all_goals
      exfalso
      refine Bytes.refutes_sound hx hr ρ ?_
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hc
      · exact Bytes.canonPath_holds hd hP _ q hq
  unfold decBytes at h
  split at h
  · rename_i heq; cases h; exact hd ρ P c _ heq hP
  · simp only at h
    split at h
    · split at h
      · cases h; exact hlits false (by assumption)
      · split at h
        · cases h; exact hlits true (by assumption)
        · cases h
    · cases h

end NoCompiler.Rel
