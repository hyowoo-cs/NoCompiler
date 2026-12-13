import NoCompiler.FP.Ops
import NoCompiler.ISA.AArch64.Rel.SoundStep

/-!
Error-bounded equivalence (docs/specification/equivalence.md "AArch64"): the floating-point part of the check, on
the relational checker's terms. A floating-point operation is a term `uf k a b c` whose meaning is
upstream's operation (`fpU`, SoundStep.lean).

* `exT`: the exact value of a term, every rounding erased; the leaves (operands that are not one of
  the covered operations of the precision) are the values of their bit patterns.
* `infer`: a forward error analysis. From bounds `|x| ≤ B` of the leaves it computes, for a term,
  `M` and `e` with `|exT t| ≤ M` and `|value of t − exT t| ≤ e` (interval magnitude and first-order
  propagation of the rounding errors, each rounding bounded by the rounding lemma, `FP/Ops.lean`),
  and checks that no operation overflows.
* `monos`: the exact value as a sum of monomials over the leaves; two terms whose sorted monomial
  lists are permutations of each other have the same exact value (`sameExact`).
* `approxOk`: both sides finite, same exact value, errors within the tolerance; `approxOk_sound`.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.FP Arm64

/-! ## Precision -/

/-- The format of a precision (`dbl`: binary64). -/
def fmtOf : Bool → FpFormat
  | true => fpFormat64
  | false => fpFormat32

theorem fmtOf_ok : (dbl : Bool) → FmtOk (fmtOf dbl)
  | true => fmtOk64
  | false => fmtOk32

/-- The bit pattern a word holds: all 64 bits, or the low 32. -/
def view : (dbl : Bool) → Word → BitVec (fmtOf dbl).width
  | true, w => w
  | false, w => w.truncate 32

/-- The value of a word as a float of the precision. -/
def valW (dbl : Bool) (w : Word) : Option Rat := fpVal (fmtOf dbl) (view dbl w)

/-! ## The covered operations -/

inductive FOp where
  | mul | add | sub
  /-- `fp3Op o1 o0`: `(±n)·m + (±a)`. -/
  | fma (o1 o0 : Bool)
  deriving DecidableEq, Repr

/-- Which operation `uf k` is (`fpK`, Exec.lean), with its precision. -/
def opOf (k : Nat) : Option (Bool × FOp) :=
  if k % 16 = 1 then
    if k / 32 = 0 then some ((k / 16) % 2 == 1, .mul)
    else if k / 32 = 2 then some ((k / 16) % 2 == 1, .add)
    else if k / 32 = 3 then some ((k / 16) % 2 == 1, .sub) else none
  else if k % 16 = 2 then
    if k / 32 < 4 then some ((k / 16) % 2 == 1, .fma (k / 32 % 2 == 1) (k / 32 / 2 % 2 == 1))
    else none
  else none

/-- The operation on bit patterns. -/
def opBits (dbl : Bool) : FOp → BitVec (fmtOf dbl).width → BitVec (fmtOf dbl).width →
    BitVec (fmtOf dbl).width → BitVec (fmtOf dbl).width
  | .mul, x, y, _ => (fpMul (fmtOf dbl) .RNE x y).1
  | .add, x, y, _ => (fpAdd (fmtOf dbl) .RNE x y).1
  | .sub, x, y, _ => (fpSub (fmtOf dbl) .RNE x y).1
  | .fma o1 o0, x, y, z => (fp3Op (fmtOf dbl) o1 o0 x y z).1

/-- The exact operation. -/
def exOp : FOp → Rat → Rat → Rat → Rat
  | .mul, x, y, _ => x * y
  | .add, x, y, _ => x + y
  | .sub, x, y, _ => x - y
  | .fma o1 o0, x, y, z => (if o1 != o0 then -x else x) * y + (if o1 then -z else z)

theorem trunc_zext (x : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 64 x) = x := by
  simp

theorem fpU_op {k : Nat} {dbl : Bool} {op : FOp} (h : opOf k = some (dbl, op)) (a b c : Word) :
    view dbl (fpU k a b c) = opBits dbl op (view dbl a) (view dbl b) (view dbl c) := by
  have hd : ((k / 16) % 2 == 1) = dbl := by
    unfold opOf at h
    split at h
    · split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      cases h
    split at h
    · split at h
      · cases h; rfl
      cases h
    cases h
  unfold fpU
  dsimp only
  rw [hd]
  unfold opOf at h
  rw [hd] at h
  by_cases h1 : k % 16 = 1
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h0 : k / 32 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h; rw [h0]
      cases dbl <;> simp [view, opBits, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
    by_cases h2 : k / 32 = 2
    · simp [h2] at h
      subst h; rw [h2]
      cases dbl <;> simp [view, opBits, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
    by_cases h3 : k / 32 = 3
    · simp [h3] at h
      subst h; rw [h3]
      cases dbl <;> simp [view, opBits, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
    simp [h0, h2, h3] at h
  · by_cases h2 : k % 16 = 2
    · simp only [h1, h2, ↓reduceIte] at h ⊢
      by_cases h4 : k / 32 < 4
      · simp [h4] at h
        subst h
        cases dbl <;> simp [view, opBits, fmtOf, evalFp3Op64, evalFp3Op32] <;> (try erw [trunc_zext])
      · simp [h4] at h
    · simp [h1, h2] at h

/-! ## Exact values -/

/-- A leaf's value (`0` if it is not finite; the analysis only uses finite leaves). -/
def leafV (ρ : Env) (dbl : Bool) (t : Tm) : Rat := (valW dbl (t.W ρ)).getD 0

/-- The exact value: roundings erased. -/
def exT (ρ : Env) (dbl : Bool) : Tm → Rat
  | .uf k a b c =>
    match opOf k with
    | some (d, op) => if d = dbl then exOp op (exT ρ dbl a) (exT ρ dbl b) (exT ρ dbl c)
        else leafV ρ dbl (.uf k a b c)
    | none => leafV ρ dbl (.uf k a b c)
  | t => leafV ρ dbl t

/-! ## Error inference -/

/-- `(M, e)` for an operation from its operands' bounds; `none` if it may overflow. -/
def boundOp (dbl : Bool) (op : FOp) (A B C : Rat × Rat) : Option (Rat × Rat) :=
  let u := uR (fmtOf dbl)
  let η := etaR (fmtOf dbl)
  let mf := maxFin (fmtOf dbl)
  match op with
  | .mul =>
    let P := (A.1 + A.2) * (B.1 + B.2)
    if P ≤ mf then some (A.1 * B.1, u * P + η + (A.1 + A.2) * B.2 + B.1 * A.2) else none
  | .add | .sub =>
    let P := (A.1 + A.2) + (B.1 + B.2)
    if P ≤ mf then some (A.1 + B.1, u * P + η + A.2 + B.2) else none
  | .fma _ _ =>
    let P := (A.1 + A.2) * (B.1 + B.2) + (C.1 + C.2)
    if P ≤ mf then some (A.1 * B.1 + C.1, u * P + η + (A.1 + A.2) * B.2 + B.1 * A.2 + C.2) else none

/-- A leaf's bound: the declared input ranges. -/
def leafB (rng : List (Tm × Rat)) (t : Tm) : Option (Rat × Rat) :=
  match rng.find? (fun p => p.1 == t) with
  | some p => if 0 ≤ p.2 then some (p.2, 0) else none
  | none => none

def infer (rng : List (Tm × Rat)) (dbl : Bool) : Tm → Option (Rat × Rat)
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        match infer rng dbl a, infer rng dbl b,
            (match op with | .fma _ _ => infer rng dbl c | _ => some (0, 0)) with
        | some A, some B, some C => boundOp dbl op A B C
        | _, _, _ => none
      else leafB rng (.uf k a b c)
    | none => leafB rng (.uf k a b c)
  | .lit w => match valW dbl w with | some v => some (v.abs, 0) | none => none
  | t => leafB rng t

/-! ## Soundness of the inference -/

/-- The declared ranges hold: each input is a finite float with `|x| ≤ B`. -/
def RangesOk (ρ : Env) (dbl : Bool) (rng : List (Tm × Rat)) : Prop :=
  ∀ p ∈ rng, ∃ v, valW dbl (p.1.W ρ) = some v ∧ v.abs ≤ p.2

/-- What `infer` promises of a term. -/
def Good (ρ : Env) (dbl : Bool) (t : Tm) (b : Rat × Rat) : Prop :=
  ∃ v, valW dbl (t.W ρ) = some v ∧ (exT ρ dbl t).abs ≤ b.1 ∧ (v - exT ρ dbl t).abs ≤ b.2 ∧ 0 ≤ b.2

theorem leafB_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng)
    {t : Tm} {b : Rat × Rat} (h : leafB rng t = some b) (hex : exT ρ dbl t = leafV ρ dbl t) :
    Good ρ dbl t b := by
  unfold leafB at h
  split at h
  · rename_i p hp
    split at h
    · cases h
      have hm := List.mem_of_find?_eq_some hp
      have he := List.find?_some hp
      simp only [beq_iff_eq] at he
      obtain ⟨v, hv, hb⟩ := hr p hm
      rw [he] at hv
      refine ⟨v, hv, ?_, ?_, Rat.le_refl⟩
      · rw [hex, leafV, hv]; exact hb
      · rw [hex, leafV, hv, Option.getD_some, Rat.sub_self]
        have : (0 : Rat).abs = 0 := by decide
        rw [this]; exact Rat.le_refl
    · cases h
  · cases h

theorem abs_le_add {v x e M : Rat} (h1 : (v - x).abs ≤ e) (h2 : x.abs ≤ M) : v.abs ≤ M + e := by
  have := abs_sub_tri v x 0
  have e1 : v - 0 = v := by grind
  have e2 : x - 0 = x := by grind
  rw [e1, e2] at this
  grind [abs_neg']

/-- `|va·vb - xa·xb| ≤ (Ma + ea)·eb + Mb·ea`. -/
theorem mul_err {va vb xa xb Ma Mb ea eb : Rat} (ha : (va - xa).abs ≤ ea) (hb : (vb - xb).abs ≤ eb)
    (hxa : xa.abs ≤ Ma) (hxb : xb.abs ≤ Mb) :
    (va * vb - xa * xb).abs ≤ (Ma + ea) * eb + Mb * ea := by
  have e : va * vb - xa * xb = va * (vb - xb) + xb * (va - xa) := by grind
  rw [e]
  have h1 := abs_add_le (va * (vb - xb)) (xb * (va - xa))
  rw [abs_mul', abs_mul'] at h1
  have hva := abs_le_add ha hxa
  have t1 := mul_le_mul' hva hb (abs_nonneg' _) (abs_nonneg' _)
  have t2 := mul_le_mul' hxb ha (abs_nonneg' _) (abs_nonneg' _)
  grind

theorem infer_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng)
    (hu : ρ.u = fpU) : ∀ (t : Tm) {b : Rat × Rat}, infer rng dbl t = some b → Good ρ dbl t b := by
  intro t
  induction t
  case uf k a b c iha ihb ihc =>
    intro bnd h
    unfold infer at h
    split at h
    · rename_i d op hop
      split at h
      · subst d
        split at h
        · rename_i A B C hA hB hC
          obtain ⟨va, hva, hxa, hea, hea0⟩ := iha hA
          obtain ⟨vb, hvb, hxb, heb, heb0⟩ := ihb hB
          have hW : (Tm.uf k a b c).W ρ = fpU k (a.W ρ) (b.W ρ) (c.W ρ) := by
            rw [← hu]; rfl
          have hex : exT ρ dbl (.uf k a b c) = exOp op (exT ρ dbl a) (exT ρ dbl b) (exT ρ dbl c) := by
            simp [exT, hop]
          have hF := fmtOf_ok dbl
          have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
          have hη0 : 0 ≤ etaR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
          have hMa := Rat.le_trans (abs_nonneg' _) hxa
          have hMb := Rat.le_trans (abs_nonneg' _) hxb
          have hva' := abs_le_add hea hxa
          have hvb' := abs_le_add heb hxb
          unfold valW at hva hvb
          unfold Good valW
          rw [hW, fpU_op hop, hex]
          cases op with
          | mul =>
            simp only [boundOp] at h
            split at h
            · cases h
              rename_i hP
              have hm : (va * vb).abs ≤ maxFin (fmtOf dbl) := by
                rw [abs_mul']; exact Rat.le_trans (mul_le_mul' hva' hvb' (abs_nonneg' _) (abs_nonneg' _)) hP
              obtain ⟨r, hr', hre⟩ := fpMul_near (fmtOf dbl) hF _ _ hva hvb hm
              refine ⟨r, hr', ?_, ?_, ?_⟩
              · simp only [exOp]; rw [abs_mul']; exact mul_le_mul' hxa hxb (abs_nonneg' _) (abs_nonneg' _)
              · simp only [exOp]
                have h1 := abs_sub_tri r (va * vb) (exT ρ dbl a * exT ρ dbl b)
                have h2 := mul_err hea heb hxa hxb
                have h3 : (va * vb).abs ≤ (A.1 + A.2) * (B.1 + B.2) := by
                  rw [abs_mul']; exact mul_le_mul' hva' hvb' (abs_nonneg' _) (abs_nonneg' _)
                have h4 := mul_le_mul_l h3 hu0
                grind
              · have := Rat.mul_nonneg (show 0 ≤ A.1 + A.2 by grind) heb0
                have := Rat.mul_nonneg hMb hea0
                have := Rat.mul_nonneg hu0 (Rat.mul_nonneg (show 0 ≤ A.1 + A.2 by grind) (show 0 ≤ B.1 + B.2 by grind))
                grind
            · cases h
          | add =>
            simp only [boundOp] at h
            split at h
            · cases h
              rename_i hP
              have hm : (va + vb).abs ≤ maxFin (fmtOf dbl) :=
                Rat.le_trans (abs_add_le _ _) (by grind)
              obtain ⟨r, hr', hre⟩ := fpAdd_near (fmtOf dbl) hF _ _ hva hvb hm
              refine ⟨r, hr', ?_, ?_, ?_⟩
              · simp only [exOp]; exact Rat.le_trans (abs_add_le _ _) (by grind)
              · simp only [exOp]
                have h1 := abs_sub_tri r (va + vb) (exT ρ dbl a + exT ρ dbl b)
                have h2 : (va + vb - (exT ρ dbl a + exT ρ dbl b)).abs ≤ A.2 + B.2 := by
                  have e : va + vb - (exT ρ dbl a + exT ρ dbl b) =
                      (va - exT ρ dbl a) + (vb - exT ρ dbl b) := by grind
                  rw [e]; exact Rat.le_trans (abs_add_le _ _) (by grind)
                have h3 : (va + vb).abs ≤ (A.1 + A.2) + (B.1 + B.2) :=
                  Rat.le_trans (abs_add_le _ _) (by grind)
                have h4 := mul_le_mul_l h3 hu0
                grind
              · have := Rat.mul_nonneg hu0 (show 0 ≤ (A.1 + A.2) + (B.1 + B.2) by grind)
                grind
            · cases h
          | sub =>
            simp only [boundOp] at h
            split at h
            · cases h
              rename_i hP
              have hsub : ∀ x y : Rat, (x - y).abs ≤ x.abs + y.abs := fun x y => by
                have := abs_add_le x (-y); rw [abs_neg'] at this
                have e : x + -y = x - y := by grind
                rw [e] at this; exact this
              have hm : (va - vb).abs ≤ maxFin (fmtOf dbl) :=
                Rat.le_trans (hsub _ _) (by grind)
              obtain ⟨r, hr', hre⟩ := fpSub_near (fmtOf dbl) hF _ _ hva hvb hm
              refine ⟨r, hr', ?_, ?_, ?_⟩
              · simp only [exOp]; exact Rat.le_trans (hsub _ _) (by grind)
              · simp only [exOp]
                have h1 := abs_sub_tri r (va - vb) (exT ρ dbl a - exT ρ dbl b)
                have h2 : (va - vb - (exT ρ dbl a - exT ρ dbl b)).abs ≤ A.2 + B.2 := by
                  have e : va - vb - (exT ρ dbl a - exT ρ dbl b) =
                      (va - exT ρ dbl a) - (vb - exT ρ dbl b) := by grind
                  rw [e]; exact Rat.le_trans (hsub _ _) (by grind)
                have h3 : (va - vb).abs ≤ (A.1 + A.2) + (B.1 + B.2) :=
                  Rat.le_trans (hsub _ _) (by grind)
                have h4 := mul_le_mul_l h3 hu0
                grind
              · have := Rat.mul_nonneg hu0 (show 0 ≤ (A.1 + A.2) + (B.1 + B.2) by grind)
                grind
            · cases h
          | fma o1 o0 =>
            obtain ⟨vc, hvc, hxc, hec, hec0⟩ := ihc hC
            have hMc := Rat.le_trans (abs_nonneg' _) hxc
            have hvc' := abs_le_add hec hxc
            unfold valW at hvc
            simp only [boundOp] at h
            split at h
            · cases h
              rename_i hP
              -- signs do not change magnitudes or errors
              have sgn : ∀ (s : Bool) (v x : Rat), ((if s then -v else v) - (if s then -x else x)).abs =
                  (v - x).abs := by
                intro s v x; cases s
                · rfl
                · simp only [ite_true]; rw [show -v - -x = -(v - x) by grind, abs_neg']
              have sgnA : ∀ (s : Bool) (v : Rat), (if s then -v else v).abs = v.abs := by
                intro s v; cases s
                · rfl
                · simp only [ite_true]; rw [abs_neg']
              generalize hn : (if (o1 != o0) = true then -va else va) = n'
              generalize hxn : (if (o1 != o0) = true then -exT ρ dbl a else exT ρ dbl a) = xn
              generalize hz : (if o1 = true then -vc else vc) = z'
              generalize hxz : (if o1 = true then -exT ρ dbl c else exT ρ dbl c) = xz
              have en : (n' - xn).abs ≤ A.2 := by rw [← hn, ← hxn, sgn]; exact hea
              have xn' : xn.abs ≤ A.1 := by rw [← hxn, sgnA]; exact hxa
              have ez : (z' - xz).abs ≤ C.2 := by rw [← hz, ← hxz, sgn]; exact hec
              have xz' : xz.abs ≤ C.1 := by rw [← hxz, sgnA]; exact hxc
              have nv : n'.abs ≤ A.1 + A.2 := abs_le_add en xn'
              have zv : z'.abs ≤ C.1 + C.2 := abs_le_add ez xz'
              have hprod : (n' * vb).abs ≤ (A.1 + A.2) * (B.1 + B.2) := by
                rw [abs_mul']; exact mul_le_mul' nv hvb' (abs_nonneg' _) (abs_nonneg' _)
              have hsum : (n' * vb + z').abs ≤ (A.1 + A.2) * (B.1 + B.2) + (C.1 + C.2) :=
                Rat.le_trans (abs_add_le _ _) (by grind)
              obtain ⟨r, hr', hre⟩ := fp3Op_near (fmtOf dbl) hF o1 o0 _ _ _ hva hvb hvc
                (by rw [hn, hz]; exact Rat.le_trans hsum hP)
              rw [hn, hz] at hre
              refine ⟨r, hr', ?_, ?_, ?_⟩
              · simp only [exOp]; rw [hxn, hxz]
                refine Rat.le_trans (abs_add_le _ _) ?_
                rw [abs_mul']
                have := mul_le_mul' xn' hxb (abs_nonneg' _) (abs_nonneg' _)
                grind
              · simp only [exOp]; rw [hxn, hxz]
                have h1 := abs_sub_tri r (n' * vb + z') (xn * exT ρ dbl b + xz)
                have h2 : (n' * vb + z' - (xn * exT ρ dbl b + xz)).abs ≤
                    (A.1 + A.2) * B.2 + B.1 * A.2 + C.2 := by
                  have e : n' * vb + z' - (xn * exT ρ dbl b + xz) =
                      (n' * vb - xn * exT ρ dbl b) + (z' - xz) := by grind
                  rw [e]
                  have := mul_err en heb xn' hxb
                  exact Rat.le_trans (abs_add_le _ _) (by grind)
                have h4 := mul_le_mul_l hsum hu0
                grind
              · have := Rat.mul_nonneg (show 0 ≤ A.1 + A.2 by grind) heb0
                have := Rat.mul_nonneg hMb hea0
                have := Rat.mul_nonneg hu0 (show 0 ≤ (A.1 + A.2) * (B.1 + B.2) + (C.1 + C.2) by
                  have := Rat.mul_nonneg (show 0 ≤ A.1 + A.2 by grind) (show 0 ≤ B.1 + B.2 by grind)
                  grind)
                grind
            · cases h
        · cases h
      · exact leafB_sound hr h (by simp [exT, hop, *])
    · exact leafB_sound hr h (by simp [exT, *])
  case lit w =>
    intro bnd h
    simp only [infer] at h
    split at h
    · rename_i v hv
      cases h
      have hv' : valW dbl ((Tm.lit w).W ρ) = some v := hv
      have hx : exT ρ dbl (.lit w) = v := by simp only [exT, leafV, hv', Option.getD_some]
      refine ⟨v, hv', ?_, ?_, Rat.le_refl⟩
      · rw [hx]; exact Rat.le_refl
      · rw [hx, Rat.sub_self]; show (0 : Rat).abs ≤ 0; decide
    · cases h
  all_goals
    intro bnd h
    exact leafB_sound hr (by simpa [infer] using h) (by simp [exT])

/-! ## Exact values as sums of monomials -/

/-- A monomial: a coefficient and a product of leaves. -/
abbrev Mono := Int × List Tm

def prodL (ρ : Env) (dbl : Bool) (l : List Tm) : Rat := l.foldr (fun t acc => leafV ρ dbl t * acc) 1

def monoV (ρ : Env) (dbl : Bool) (m : Mono) : Rat := (m.1 : Rat) * prodL ρ dbl m.2

def polyV (ρ : Env) (dbl : Bool) (p : List Mono) : Rat := p.foldr (fun m acc => monoV ρ dbl m + acc) 0

def pmul (p q : List Mono) : List Mono := p.flatMap fun m => q.map fun n => (m.1 * n.1, m.2 ++ n.2)

def pneg (p : List Mono) : List Mono := p.map fun m => (-m.1, m.2)

def psgn (s : Bool) (p : List Mono) : List Mono := if s then pneg p else p

def monos (dbl : Bool) : Tm → List Mono
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        match op with
        | .mul => pmul (monos dbl a) (monos dbl b)
        | .add => monos dbl a ++ monos dbl b
        | .sub => monos dbl a ++ pneg (monos dbl b)
        | .fma o1 o0 => pmul (psgn (o1 != o0) (monos dbl a)) (monos dbl b) ++ psgn o1 (monos dbl c)
      else [(1, [.uf k a b c])]
    | none => [(1, [.uf k a b c])]
  | .lit w => if w = 0 then [] else [(1, [.lit w])]
  | t => [(1, [t])]

theorem prodL_append (ρ : Env) (dbl : Bool) (l1 l2 : List Tm) :
    prodL ρ dbl (l1 ++ l2) = prodL ρ dbl l1 * prodL ρ dbl l2 := by
  induction l1 with
  | nil => simp only [prodL, List.nil_append, List.foldr_nil]; grind
  | cons t l ih => simp only [prodL, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem polyV_append (ρ : Env) (dbl : Bool) (p q : List Mono) :
    polyV ρ dbl (p ++ q) = polyV ρ dbl p + polyV ρ dbl q := by
  induction p with
  | nil => simp only [polyV, List.nil_append, List.foldr_nil]; grind
  | cons m p ih => simp only [polyV, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem polyV_scale (ρ : Env) (dbl : Bool) (m : Mono) (q : List Mono) :
    polyV ρ dbl (q.map fun n => (m.1 * n.1, m.2 ++ n.2)) = monoV ρ dbl m * polyV ρ dbl q := by
  induction q with
  | nil => simp only [polyV, List.map_nil, List.foldr_nil]; grind
  | cons n q ih =>
    simp only [polyV, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]; simp only [monoV, prodL_append, Rat.intCast_mul]; grind

theorem polyV_pmul (ρ : Env) (dbl : Bool) (p q : List Mono) :
    polyV ρ dbl (pmul p q) = polyV ρ dbl p * polyV ρ dbl q := by
  induction p with
  | nil => simp only [pmul, polyV, List.flatMap_nil, List.foldr_nil]; grind
  | cons m p ih =>
    simp only [pmul, List.flatMap_cons] at ih ⊢
    rw [polyV_append, polyV_scale, ih]; simp only [polyV, List.foldr_cons]; grind

theorem polyV_pneg (ρ : Env) (dbl : Bool) (p : List Mono) : polyV ρ dbl (pneg p) = -polyV ρ dbl p := by
  induction p with
  | nil => simp only [pneg, polyV, List.map_nil, List.foldr_nil]; grind
  | cons m p ih =>
    simp only [pneg, polyV, List.map_cons, List.foldr_cons, monoV] at ih ⊢
    rw [ih]; simp only [Rat.intCast_neg]; grind

theorem polyV_psgn (ρ : Env) (dbl : Bool) (s : Bool) (p : List Mono) :
    polyV ρ dbl (psgn s p) = if s then -polyV ρ dbl p else polyV ρ dbl p := by
  cases s
  · rfl
  · exact polyV_pneg ρ dbl p

theorem polyV_leaf (ρ : Env) (dbl : Bool) (t : Tm) : polyV ρ dbl [(1, [t])] = leafV ρ dbl t := by
  simp only [polyV, monoV, prodL, List.foldr_cons, List.foldr_nil]; grind

theorem monos_sound (ρ : Env) (dbl : Bool) : ∀ t : Tm, polyV ρ dbl (monos dbl t) = exT ρ dbl t := by
  intro t
  induction t
  case uf k a b c iha ihb ihc =>
    unfold monos exT
    split
    · rename_i d op hop
      split
      · subst d
        cases op with
        | mul => rw [polyV_pmul, iha, ihb]; rfl
        | add => rw [polyV_append, iha, ihb]; rfl
        | sub => rw [polyV_append, polyV_pneg, iha, ihb]; simp only [exOp]; try grind
        | fma o1 o0 =>
          rw [polyV_append, polyV_pmul, polyV_psgn, polyV_psgn, iha, ihb, ihc]
          cases o1 <;> cases o0 <;> simp [exOp]
      · exact polyV_leaf ρ dbl _
    · exact polyV_leaf ρ dbl _
  case lit w =>
    unfold monos exT
    split
    · rename_i h; subst h
      show (0 : Rat) = (valW dbl (0 : Word)).getD 0
      cases dbl <;> rfl
    · exact polyV_leaf ρ dbl _
  all_goals exact polyV_leaf ρ dbl _

/-- Insertion of `t` before the first leaf not below it (structural, so the kernel evaluates it). -/
def ins (t : Tm) : List Tm → List Tm
  | [] => [t]
  | u :: l => if Tm.cmp t u != .gt then t :: u :: l else u :: ins t l

def isort : List Tm → List Tm
  | [] => []
  | t :: l => ins t (isort l)

theorem ins_perm (t : Tm) : ∀ l : List Tm, (ins t l).Perm (t :: l)
  | [] => List.Perm.refl _
  | u :: l => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm t l).cons u).trans (List.Perm.swap t u l)

theorem isort_perm : ∀ l : List Tm, (isort l).Perm l
  | [] => List.Perm.refl _
  | t :: l => (ins_perm t (isort l)).trans ((isort_perm l).cons t)

/-- The canonical form: each monomial's leaves sorted (any order serves soundness). -/
def canon (p : List Mono) : List Mono :=
  p.map fun m => (m.1, isort m.2)

theorem prodL_perm (ρ : Env) (dbl : Bool) {l1 l2 : List Tm} (h : l1.Perm l2) :
    prodL ρ dbl l1 = prodL ρ dbl l2 :=
  List.Perm.foldr_eq' h (fun _ _ _ _ _ => by grind) 1

theorem polyV_perm (ρ : Env) (dbl : Bool) {p q : List Mono} (h : p.Perm q) :
    polyV ρ dbl p = polyV ρ dbl q :=
  List.Perm.foldr_eq' h (fun _ _ _ _ _ => by grind) 0

theorem polyV_canon (ρ : Env) (dbl : Bool) (p : List Mono) : polyV ρ dbl (canon p) = polyV ρ dbl p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [canon, polyV, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]; simp only [monoV]
    rw [prodL_perm ρ dbl (isort_perm _)]

/-- Same exact value: the canonical monomial lists are permutations of each other. -/
def sameExact (dbl : Bool) (a b : Tm) : Bool := (canon (monos dbl a)).isPerm (canon (monos dbl b))

theorem sameExact_sound {ρ : Env} {dbl : Bool} {a b : Tm} (h : sameExact dbl a b = true) :
    exT ρ dbl a = exT ρ dbl b := by
  rw [← monos_sound ρ dbl a, ← monos_sound ρ dbl b, ← polyV_canon ρ dbl (monos dbl a),
    ← polyV_canon ρ dbl (monos dbl b)]
  exact polyV_perm ρ dbl (List.isPerm_iff.1 h)

/-! ## The approximate check of one output -/

/-- A term whose low 32 bits are zero: a multiple of `2^32` (Norm.lean writes `x << n` as
    `2^n · x`). -/
def hiZero : Tm → Bool
  | .rop .mul (.lit k) _ => k.toNat % 2 ^ 32 == 0
  | .rop .mul _ (.lit k) => k.toNat % 2 ^ 32 == 0
  | _ => false

/-- A binary32 value read back from memory, as far as its low 32 bits go: the mask of the read
    (`and v 0xffffffff`, Norm.lean's `extract`) dropped, and the high half of a 64-bit join
    (`l0 | 2^32·l1`, a vector register's low 64 bits stored whole) dropped. -/
def stripMask : Tm → Tm
  | .rop .and a b =>
    if b = .lit 0xffffffff#64 then stripMask a else if a = .lit 0xffffffff#64 then stripMask b
    else .rop .and a b
  | .rop .or a b =>
    if hiZero b then stripMask a else if hiZero a then stripMask b else .rop .or a b
  | t => t

def low32 (dbl : Bool) (t : Tm) : Tm := if dbl then t else stripMask t

theorem low_mul_zero (x y : Word) (h : x.toNat % 2 ^ 32 = 0) : BitVec.setWidth 32 (x * y) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
    Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
  rfl

theorem hiZero_low (ρ : Env) (t : Tm) (h : hiZero t = true) : BitVec.setWidth 32 (t.W ρ) = 0 := by
  unfold hiZero at h
  split at h
  · rename_i k a
    show BitVec.setWidth 32 (evalR .mul k (a.W ρ)) = 0
    exact low_mul_zero _ _ (by simpa using h)
  · rename_i a k _
    show BitVec.setWidth 32 (evalR .mul (a.W ρ) k) = 0
    simp only [evalR]; rw [BitVec.mul_comm]; exact low_mul_zero _ _ (by simpa using h)
  · cases h

theorem stripMask_low (ρ : Env) (t : Tm) :
    BitVec.setWidth 32 ((stripMask t).W ρ) = BitVec.setWidth 32 (t.W ρ) := by
  have hm : ∀ a : Word, BitVec.setWidth 32 (a &&& 0xffffffff#64) = BitVec.setWidth 32 a := by
    intro a
    rw [BitVec.setWidth_and]
    have : BitVec.setWidth 32 (0xffffffff#64) = BitVec.allOnes 32 := by decide
    rw [this, BitVec.and_allOnes]
  induction t with
  | rop op a b iha ihb =>
    cases op
    case and =>
      simp only [stripMask]
      by_cases h1 : b = .lit 0xffffffff#64
      · subst h1
        simp only [↓reduceIte]
        show _ = BitVec.setWidth 32 (evalR .and (a.W ρ) 0xffffffff#64)
        simp only [evalR]; rw [hm, iha]
      · by_cases h2 : a = .lit 0xffffffff#64
        · subst h2
          simp only [h1, ↓reduceIte]
          show _ = BitVec.setWidth 32 (evalR .and 0xffffffff#64 (b.W ρ))
          simp only [evalR]; rw [BitVec.and_comm, hm, ihb]
        · simp only [h1, h2, ↓reduceIte]
    case or =>
      simp only [stripMask]
      have hor : BitVec.setWidth 32 ((Tm.rop .or a b).W ρ) =
          BitVec.setWidth 32 (a.W ρ) ||| BitVec.setWidth 32 (b.W ρ) := by
        show BitVec.setWidth 32 (evalR .or (a.W ρ) (b.W ρ)) = _
        simp only [evalR]; rw [BitVec.setWidth_or]
      by_cases h1 : hiZero b = true
      · simp only [h1, ↓reduceIte]
        rw [hor, hiZero_low ρ b h1, iha]; simp
      · by_cases h2 : hiZero a = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          rw [hor, hiZero_low ρ a h2, ihb]; simp
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    all_goals rfl
  | _ => rfl

theorem low32_val (ρ : Env) (dbl : Bool) (t : Tm) : valW dbl ((low32 dbl t).W ρ) = valW dbl (t.W ρ) := by
  cases dbl
  · show valW false ((stripMask t).W ρ) = valW false (t.W ρ)
    unfold valW view
    simp only [BitVec.truncate_eq_setWidth, stripMask_low]
  · rfl

/-- Both sides finite, same exact value, the two inferred errors within `ε`. -/
def approxOk (rng : List (Tm × Rat)) (dbl : Bool) (ε : Rat) (a b : Tm) : Bool :=
  sameExact dbl a b &&
    match infer rng dbl a, infer rng dbl b with
    | some A, some B => decide (A.2 + B.2 ≤ ε)
    | _, _ => false

theorem approxOk_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} {ε : Rat} {a b : Tm}
    (hr : RangesOk ρ dbl rng) (hu : ρ.u = fpU) (h : approxOk rng dbl ε a b = true) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ ε := by
  unfold approxOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs, hi⟩ := h
  split at hi
  · rename_i A B hA hB
    obtain ⟨va, hva, -, hea, -⟩ := infer_sound hr hu a hA
    obtain ⟨vb, hvb, -, heb, -⟩ := infer_sound hr hu b hB
    refine ⟨va, vb, hva, hvb, ?_⟩
    have he := sameExact_sound (ρ := ρ) hs
    rw [he] at hea
    have := abs_sub_tri va (exT ρ dbl b) vb
    have e : (exT ρ dbl b - vb).abs = (vb - exT ρ dbl b).abs := by
      rw [show exT ρ dbl b - vb = -(vb - exT ρ dbl b) by grind, abs_neg']
    have := of_decide_eq_true hi
    grind
  · cases hi

/-! ## A leaf carried through a loop

An accumulator `a` (the value a loop's cut holds) enters an iteration's result linearly: the
result's exact value is `a` plus the rest of its monomials (`restOf`). Two sides whose rests
agree differ, exactly, by their accumulators' difference. -/

/-- `t`'s canonical monomials with the leaf `a` (coefficient 1) taken out. -/
def restOf (dbl : Bool) (a t : Tm) : Option (List Mono) :=
  let p := canon (monos dbl t)
  if p.contains (1, [a]) then some (p.erase (1, [a])) else none

theorem restOf_sound {ρ : Env} {dbl : Bool} {a t : Tm} {r : List Mono} (h : restOf dbl a t = some r) :
    exT ρ dbl t = leafV ρ dbl a + polyV ρ dbl r := by
  unfold restOf at h
  simp only at h
  split at h
  · cases h
    rename_i hc
    have hp := List.perm_cons_erase (List.contains_iff_mem.1 hc)
    rw [← monos_sound, ← polyV_canon, polyV_perm ρ dbl hp]
    simp [polyV, monoV, prodL]
  · cases h

/-- A bound on a product of leaves, from their declared ranges. -/
def prodB (rng : List (Tm × Rat)) : List Tm → Option Rat
  | [] => some 1
  | t :: l =>
    match leafB rng t, prodB rng l with
    | some b, some p => some (b.1 * p)
    | _, _ => none

/-- A bound on a sum of monomials. -/
def polyB (rng : List (Tm × Rat)) : List Mono → Option Rat
  | [] => some 0
  | m :: p =>
    match prodB rng m.2, polyB rng p with
    | some x, some y => some ((m.1 : Rat).abs * x + y)
    | _, _ => none

theorem leafB_abs {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} {t : Tm} {b : Rat × Rat}
    (hr : RangesOk ρ dbl rng) (h : leafB rng t = some b) : (leafV ρ dbl t).abs ≤ b.1 ∧ 0 ≤ b.1 := by
  unfold leafB at h
  split at h
  · rename_i p hp
    split at h
    · rename_i h0
      cases h
      have hm := List.mem_of_find?_eq_some hp
      have he := List.find?_some hp
      simp only [beq_iff_eq] at he
      obtain ⟨v, hv, hb⟩ := hr p hm
      rw [he] at hv
      exact ⟨by rw [leafV, hv]; exact hb, h0⟩
    · cases h
  · cases h

theorem prodB_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng) :
    ∀ (l : List Tm) {x : Rat}, prodB rng l = some x → (prodL ρ dbl l).abs ≤ x ∧ 0 ≤ x
  | [], x, h => by
    cases h; exact ⟨show (1 : Rat).abs ≤ 1 by decide, by decide⟩
  | t :: l, x, h => by
    unfold prodB at h
    split at h
    · rename_i b p hb hp
      cases h
      obtain ⟨h1, h2⟩ := leafB_abs hr hb
      obtain ⟨h3, h4⟩ := prodB_sound hr l hp
      refine ⟨?_, Rat.mul_nonneg h2 h4⟩
      show (leafV ρ dbl t * prodL ρ dbl l).abs ≤ _
      rw [abs_mul']
      exact mul_le_mul' h1 h3 (abs_nonneg' _) (abs_nonneg' _)
    · cases h

theorem polyB_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng) :
    ∀ (p : List Mono) {y : Rat}, polyB rng p = some y → (polyV ρ dbl p).abs ≤ y
  | [], y, h => by cases h; show (0 : Rat).abs ≤ 0; decide
  | m :: p, y, h => by
    unfold polyB at h
    split at h
    · rename_i x z hx hz
      cases h
      obtain ⟨h1, _⟩ := prodB_sound hr m.2 hx
      have h3 := polyB_sound hr p hz
      show (monoV ρ dbl m + polyV ρ dbl p).abs ≤ _
      have := abs_add_le (monoV ρ dbl m) (polyV ρ dbl p)
      have hm : (monoV ρ dbl m).abs ≤ (m.1 : Rat).abs * x := by
        unfold monoV; rw [abs_mul']; exact mul_le_mul_l h1 (abs_nonneg' _)
      grind
    · cases h

/-- One iteration's growth: the result is the accumulator moved by at most the rest's bound
    plus the inferred rounding error. -/
theorem grow_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng)
    (hu : ρ.u = fpU) {a t : Tm} {r : List Mono} {bt : Rat × Rat} {x : Rat}
    (hR : restOf dbl a t = some r) (hi : infer rng dbl t = some bt) (hb : polyB rng r = some x) :
    ∃ v, valW dbl (t.W ρ) = some v ∧ (v - leafV ρ dbl a).abs ≤ x + bt.2 := by
  obtain ⟨v, hv, -, he, -⟩ := infer_sound hr hu t hi
  refine ⟨v, hv, ?_⟩
  rw [restOf_sound hR] at he
  have h1 := polyB_sound hr r hb
  have := abs_add_le (v - (leafV ρ dbl a + polyV ρ dbl r)) (polyV ρ dbl r)
  rw [show v - (leafV ρ dbl a + polyV ρ dbl r) + polyV ρ dbl r = v - leafV ρ dbl a by grind] at this
  grind

/-- Two sides with the same rest: their results differ by their accumulators' difference, up
    to the two inferred errors. -/
theorem pair_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng)
    (hu : ρ.u = fpU) {a b tL tR : Tm} {rL rR : List Mono} {bL bR : Rat × Rat}
    (hL : restOf dbl a tL = some rL) (hR : restOf dbl b tR = some rR) (hp : rL.isPerm rR = true)
    (iL : infer rng dbl tL = some bL) (iR : infer rng dbl tR = some bR) :
    ∃ vL vR, valW dbl (tL.W ρ) = some vL ∧ valW dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ (leafV ρ dbl a - leafV ρ dbl b).abs + (bL.2 + bR.2) := by
  obtain ⟨vL, hvL, -, heL, -⟩ := infer_sound hr hu tL iL
  obtain ⟨vR, hvR, -, heR, -⟩ := infer_sound hr hu tR iR
  refine ⟨vL, vR, hvL, hvR, ?_⟩
  rw [restOf_sound hL] at heL
  rw [restOf_sound hR, ← polyV_perm ρ dbl (List.isPerm_iff.1 hp)] at heR
  have e : vL - vR = (vL - (leafV ρ dbl a + polyV ρ dbl rL)) + (leafV ρ dbl a - leafV ρ dbl b) +
      -(vR - (leafV ρ dbl b + polyV ρ dbl rL)) := by grind
  rw [e]
  have t1 := abs_add_le ((vL - (leafV ρ dbl a + polyV ρ dbl rL)) + (leafV ρ dbl a - leafV ρ dbl b))
    (-(vR - (leafV ρ dbl b + polyV ρ dbl rL)))
  have t2 := abs_add_le (vL - (leafV ρ dbl a + polyV ρ dbl rL)) (leafV ρ dbl a - leafV ρ dbl b)
  rw [abs_neg'] at t1
  grind


/-! ### Several accumulators (a vector register's lanes) -/

/-- The sum of leaves' values. -/
def sumV (ρ : Env) (dbl : Bool) (l : List Tm) : Rat := l.foldr (fun a acc => leafV ρ dbl a + acc) 0

/-- The monomials of `p` without one `(1, [a])` per accumulator `a`. -/
def restFrom (p : List Mono) : List Tm → Option (List Mono)
  | [] => some p
  | a :: as => if p.contains (1, [a]) then restFrom (p.erase (1, [a])) as else none

theorem restFrom_sound (ρ : Env) (dbl : Bool) :
    ∀ (as : List Tm) (p r : List Mono), restFrom p as = some r →
      polyV ρ dbl p = sumV ρ dbl as + polyV ρ dbl r
  | [], p, r, h => by
    simp only [restFrom, Option.some.injEq] at h; subst h; simp only [sumV, List.foldr]; grind
  | a :: as, p, r, h => by
    simp only [restFrom] at h
    split at h
    · rename_i hc
      have hp := List.perm_cons_erase (List.contains_iff_mem.1 hc)
      have IH := restFrom_sound ρ dbl as _ r h
      have hm : polyV ρ dbl ((1, [a]) :: p.erase (1, [a])) = leafV ρ dbl a + polyV ρ dbl (p.erase (1, [a])) := by
        simp [polyV, monoV, prodL]
      rw [polyV_perm ρ dbl hp, hm, IH]
      simp only [sumV, List.foldr]
      grind
    · cases h

/-- A term's exact value minus its accumulators: the rest. -/
def restOfL (dbl : Bool) (as : List Tm) (t : Tm) : Option (List Mono) :=
  restFrom (canon (monos dbl t)) as

theorem restOfL_sound {ρ : Env} {dbl : Bool} {as : List Tm} {t : Tm} {r : List Mono}
    (h : restOfL dbl as t = some r) : exT ρ dbl t = sumV ρ dbl as + polyV ρ dbl r := by
  rw [← monos_sound, ← polyV_canon]; exact restFrom_sound ρ dbl as _ r h

/-- Two sides with the same rest: their results differ by their accumulators' sums'
    difference, up to the two inferred errors. -/
theorem pairL_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng)
    (hu : ρ.u = fpU) {as bs : List Tm} {tL tR : Tm} {rL rR : List Mono} {bL bR : Rat × Rat}
    (hL : restOfL dbl as tL = some rL) (hR : restOfL dbl bs tR = some rR) (hp : rL.isPerm rR = true)
    (iL : infer rng dbl tL = some bL) (iR : infer rng dbl tR = some bR) :
    ∃ vL vR, valW dbl (tL.W ρ) = some vL ∧ valW dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ (sumV ρ dbl as - sumV ρ dbl bs).abs + (bL.2 + bR.2) := by
  obtain ⟨vL, hvL, -, heL, -⟩ := infer_sound hr hu tL iL
  obtain ⟨vR, hvR, -, heR, -⟩ := infer_sound hr hu tR iR
  refine ⟨vL, vR, hvL, hvR, ?_⟩
  rw [restOfL_sound hL] at heL
  rw [restOfL_sound hR, ← polyV_perm ρ dbl (List.isPerm_iff.1 hp)] at heR
  have e : vL - vR = (vL - (sumV ρ dbl as + polyV ρ dbl rL)) + (sumV ρ dbl as - sumV ρ dbl bs) +
      -(vR - (sumV ρ dbl bs + polyV ρ dbl rL)) := by grind
  rw [e]
  have t1 := abs_add_le ((vL - (sumV ρ dbl as + polyV ρ dbl rL)) + (sumV ρ dbl as - sumV ρ dbl bs))
    (-(vR - (sumV ρ dbl bs + polyV ρ dbl rL)))
  have t2 := abs_add_le (vL - (sumV ρ dbl as + polyV ρ dbl rL)) (sumV ρ dbl as - sumV ρ dbl bs)
  rw [abs_neg'] at t1
  grind

/-- The larger of two bounds. -/
def maxR (a b : Rat) : Rat := if a ≤ b then b else a

theorem le_maxR_l (a b : Rat) : a ≤ maxR a b := by unfold maxR; split <;> grind
theorem le_maxR_r (a b : Rat) : b ≤ maxR a b := by unfold maxR; split <;> grind

/-- One iteration of each lane (accumulator `a`, its next value `t`): the lanes' rests, the
    largest growth of a lane's magnitude, the sum of their inferred errors. -/
def lanesB (rng : List (Tm × Rat)) (dbl : Bool) : List (Tm × Tm) → Option (List Mono × Rat × Rat)
  | [] => some ([], 0, 0)
  | (a, t) :: l =>
    match restOf dbl a t, infer rng dbl t, lanesB rng dbl l with
    | some r, some i, some (rs, g, es) =>
      match polyB rng r with
      | some x => some (r ++ rs, maxR (x + i.2) g, i.2 + es)
      | none => none
    | _, _, _ => none

theorem lanesB_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Rat)} (hr : RangesOk ρ dbl rng)
    (hu : ρ.u = fpU) :
    ∀ (l : List (Tm × Tm)) {rs : List Mono} {g es : Rat}, lanesB rng dbl l = some (rs, g, es) →
      (∀ p ∈ l, ∃ v, valW dbl (p.2.W ρ) = some v ∧ (v - leafV ρ dbl p.1).abs ≤ g) ∧
      (sumV ρ dbl (l.map (·.2)) - (sumV ρ dbl (l.map (·.1)) + polyV ρ dbl rs)).abs ≤ es ∧ 0 ≤ g
  | [], rs, g, es, h => by
    simp only [lanesB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by simp, ?_, by decide⟩
    simp only [List.map_nil, sumV, polyV, List.foldr]
    rw [show ((0:Rat) - (0 + 0)) = 0 by grind]
    show (0:Rat).abs ≤ 0
    decide
  | (a, t) :: l, rs, g, es, h => by
    simp only [lanesB] at h
    split at h
    · rename_i r i rs' g' es' hR hi hl
      split at h
      · rename_i x hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨IH1, IH2, IH3⟩ := lanesB_sound hr hu l hl
        obtain ⟨v, hv, hgrow⟩ := grow_sound hr hu hR hi hx
        obtain ⟨v', hv', -, he, -⟩ := infer_sound hr hu t hi
        rw [hv] at hv'; cases hv'
        rw [restOf_sound hR] at he
        have hlv : leafV ρ dbl t = v := by simp [leafV, hv]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨v, hv, Rat.le_trans hgrow (le_maxR_l _ _)⟩
          · obtain ⟨w, hw, hb⟩ := IH1 p hp
            exact ⟨w, hw, Rat.le_trans hb (le_maxR_r _ _)⟩
        · simp only [List.map_cons, sumV, List.foldr, polyV_append] at IH2 ⊢
          rw [hlv]
          have := abs_add_le (v - (leafV ρ dbl a + polyV ρ dbl r))
            (List.foldr (fun a acc => leafV ρ dbl a + acc) 0 (l.map (·.2)) -
              (List.foldr (fun a acc => leafV ρ dbl a + acc) 0 (l.map (·.1)) + polyV ρ dbl rs'))
          grind
        · exact Rat.le_trans IH3 (le_maxR_r _ _)
      · cases h
    · cases h

end NoCompiler.ISA.AArch64.Rel.Approx
