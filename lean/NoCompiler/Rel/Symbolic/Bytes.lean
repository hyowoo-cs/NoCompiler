import NoCompiler.Rel.Symbolic.Agree

/-! # Deciding conditions over at most two loaded bytes by enumeration

`decBytes dec`: `dec`, and when it does not decide a condition `c` whose loads are at most two
one-byte loads (`lbu`), every value `0 … 255` of each: the literals of the path, their load
addresses first rewritten to the loads' addresses where `dec` proves them equal (`canon`), and `c`
assumed true or false, that are closed once the loads are replaced by the values (`subst`, `closed`)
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

/-- A valuation where nothing matters (closed terms). -/
def env0 : Env := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩

/-- Substitute one byte at a time, pruning a prefix as soon as a literal is false. -/
def refutesPrefix (xs : List Tm) (L : List (Tm × Bool)) : Bool :=
  let (ground, openL) := L.partition fun q => closed q.1
  ground.any (fun q => q.1.B env0 != q.2) ||
    match xs with
    | [] => false
    | x :: rest => (List.range 256).all fun n =>
        refutesPrefix rest (openL.map fun q => (subst x (.lit (BitVec.ofNat 64 n)) q.1, q.2))

theorem byte_val {m a : Tm} (ρ : Env) :
    (Tm.ld .lbu m a).eval ρ = (Tm.lit (BitVec.ofNat 64 ((Tm.ld .lbu m a).W ρ).toNat)).eval ρ ∧
      ((Tm.ld .lbu m a).W ρ).toNat < 256 := by
  have hlt : readLE (m.M ρ) (a.W ρ) 1 < 256 := by
    have := NoCompiler.Machine.readLE_lt (m.M ρ) (a.W ρ) 1; simpa using this
  have hw : (Tm.ld .lbu m a).W ρ = BitVec.ofNat 64 (readLE (m.M ρ) (a.W ρ) 1) := rfl
  refine ⟨?_, ?_⟩
  · simp only [Tm.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · rw [hw, BitVec.toNat_ofNat]; omega

theorem refutesPrefix_sound {xs : List Tm} (hx : ∀ x ∈ xs, ∃ m a, x = .ld .lbu m a)
    {L : List (Tm × Bool)} (h : refutesPrefix xs L = true) (ρ : Env) (hL : ∀ q ∈ L, q.1.B ρ = q.2) :
    False := by
  induction xs generalizing L with
  | nil =>
    simp only [refutesPrefix.eq_def, Bool.or_false] at h
    obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 h
    have hm := List.mem_filter.1 (by simpa [List.partition_eq_filter_filter] using hq :
      q ∈ L.filter (fun q => closed q.1))
    have he := closed_eval (ρ := env0) (ρ' := ρ) hm.2
    exact (bne_iff_ne.mp hc) (congrArg V.B he |>.trans (hL q hm.1))
  | cons x xs ih =>
    unfold refutesPrefix at h
    rcases Bool.or_eq_true_iff.mp h with hg | hr
    · obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 hg
      have hm := List.mem_filter.1 (by simpa [List.partition_eq_filter_filter] using hq :
        q ∈ L.filter (fun q => closed q.1))
      have he := closed_eval (ρ := env0) (ρ' := ρ) hm.2
      exact (bne_iff_ne.mp hc) (congrArg V.B he |>.trans (hL q hm.1))
    · obtain ⟨m, a, rfl⟩ := hx x List.mem_cons_self
      obtain ⟨he, hn⟩ := byte_val (m := m) (a := a) ρ
      apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (List.all_eq_true.1 hr _ (List.mem_range.2 hn))
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have hm := List.mem_filter.1 (by simpa [List.partition_eq_filter_filter] using hp :
        p ∈ L.filter (fun q => !closed q.1))
      exact (congrArg V.B (subst_eval he p.1)).trans (hL p hm.1)

/-- Remove literals that still depend on other values after both bytes are substituted. -/
def refutes (xs : List Tm) (L : List (Tm × Bool)) : Bool :=
  refutesPrefix xs (L.filter fun q => closed (xs.foldl (fun t x => subst x (.lit 0) t) q.1))

theorem refutes_sound {xs : List Tm} (hx : ∀ x ∈ xs, ∃ m a, x = .ld .lbu m a)
    {L : List (Tm × Bool)} (h : refutes xs L = true) (ρ : Env) (hL : ∀ q ∈ L, q.1.B ρ = q.2) :
    False :=
  refutesPrefix_sound hx h ρ (fun q hq => hL q (List.mem_filter.1 hq).1)

/-- The addresses of loads. -/
def addrs (xs : List Tm) : List Tm := xs.filterMap fun | .ld _ _ a => some a | _ => none

/-- The path with its load addresses rewritten to those of `xs` where `dec` proves them equal. -/
def canonPath (dec : Path → Tm → Option Bool) (P : Path) (xs : List Tm) : Path :=
  let possible := P.filter fun q =>
    closed ((byteLds q.1).foldl (fun t x => subst x (.lit 0) t) q.1)
  let rewrite := Reorder.canonWithInputs dec P (addrs xs) (possible.map Prod.fst)
  possible.map fun q => (rewrite q.1, q.2)

theorem canonPath_holds {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path}
    {ρ : Env} (hP : P.Holds ρ) (xs : List Tm) : (canonPath dec P xs).Holds ρ := by
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
  unfold Tm.B
  rw [Reorder.canonWithInputs_eval hd hP]
  exact hP q0 (List.mem_filter.1 hq0).1

end Bytes

/-- Decide a condition by trying both values and refuting closed byte assignments. -/
def decideByteValues (canonDec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  let xs := (Bytes.byteLds c).eraseDups
  if xs.length ≤ 2 then
    let P' := Bytes.canonPath canonDec P xs
    if Bytes.refutes xs ((c, false) :: P') then some true
    else if Bytes.refutes xs ((c, true) :: P') then some false
    else none
  else none

theorem decideByteValues_sound {canonDec : Path → Tm → Option Bool} (hd : DecSound canonDec) :
    DecSound (decideByteValues canonDec) := by
  intro ρ P c b h hP
  have hx : ∀ x ∈ (Bytes.byteLds c).eraseDups, ∃ m a, x = .ld .lbu m a :=
    fun x hx => Bytes.mem_byteLds (List.mem_eraseDups.1 hx)
  have hlits : ∀ v : Bool, Bytes.refutes (Bytes.byteLds c).eraseDups
      ((c, v) :: Bytes.canonPath canonDec P (Bytes.byteLds c).eraseDups) = true →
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
  unfold decideByteValues at h
  simp only at h
  split at h
  · split at h
    · cases h; exact hlits false (by assumption)
    · split at h
      · cases h; exact hlits true (by assumption)
      · cases h
  · cases h

/-- Try linear address equalities before asking the full arithmetic decision for aliases. -/
def decBytes (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  (dec P c).orElse fun _ =>
    (decideByteValues decLin P c).orElse fun _ => decideByteValues dec P c

theorem decBytes_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) :
    DecSound (decBytes dec) := by
  intro ρ P c b h hP
  unfold decBytes Option.orElse at h
  split at h
  · rename_i he; cases h; exact hd ρ P c _ he hP
  · split at h
    · rename_i he; cases h; exact decideByteValues_sound decLin_sound ρ P c _ he hP
    · exact decideByteValues_sound hd ρ P c b h hP

end NoCompiler.Rel
