import NoCompiler.Machine.Word64

/-! Memory effects of a returning Linux system call (ISA-free): the result word, unmapped and zeroed
regions, copies and byte writes, applied to a byte memory, with their frame. The ISA adapters
(`Linux/RV64/Process`) apply them to a machine state. -/
namespace NoCompiler.Deployment.Linux
open NoCompiler

abbrev Mem := Word → Byte

structure Effects where
  result : Word
  unmap : List (Region)
  zero : List (Region)
  copies : List (Region × Word)
  writes : List (Word × Byte)

private def inRange (r : Region) (p : Word) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.size

private instance (r : Region) (p : Word) : Decidable (inRange r p) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Effects.touches (e : Effects) (p : Word) : Prop :=
  (∃ r ∈ e.unmap ++ e.zero, inRange r p) ∨
  (∃ c ∈ e.copies, inRange c.1 p) ∨
  (∃ w ∈ e.writes, w.1 = p)

private def clearRange (m : Mem) (r : Region) : Mem :=
  fun p => if inRange r p then 0 else m p

private def copyRange (source m : Mem) (c : Region × Word) : Mem :=
  fun p => if inRange c.1 p then source (c.2 + (p - c.1.base)) else m p

private def writeByte (m : Mem) (w : Word × Byte) : Mem :=
  fun p => if w.1 = p then w.2 else m p

/-- The backing of an unmapped byte is projected as zero. Permission checks
use the updated OS state independently of this backing. Copies read from the
original backing, as in LPS. -/
def Effects.apply (e : Effects) (m : Mem) : Mem :=
  e.writes.foldl writeByte
    (e.copies.foldl (copyRange m) ((e.unmap ++ e.zero).foldl clearRange m))

private theorem fold_frame {α : Type} (step : Mem → α → Mem) (p : Word)
    (xs : List α) (good : ∀ x ∈ xs, ∀ m, step m x p = m p) (m : Mem) :
    (xs.foldl step m) p = m p := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (fun y hy => good y (List.mem_cons_of_mem _ hy)) _).trans
      (good x List.mem_cons_self m)

theorem Effects.frame (e : Effects) (m : Mem) {p : Word} (outside : ¬ e.touches p) :
    e.apply m p = m p := by
  unfold apply
  rw [fold_frame writeByte p _ (fun w hw m => by
    have h : w.1 ≠ p := fun eq => outside (.inr (.inr ⟨w, hw, eq⟩))
    simp [writeByte, h])]
  rw [fold_frame (copyRange m) p _ (fun c hc mem => by
    have h : ¬ inRange c.1 p := fun inside => outside (.inr (.inl ⟨c, hc, inside⟩))
    exact ite_eq_right h)]
  apply fold_frame
  intro r hr mem
  have h : ¬ inRange r p := fun inside => outside (.inl ⟨r, hr, inside⟩)
  exact ite_eq_right h

/-- Identical kernel effects preserve backing agreement outside a zone
when each copy feeding an observed byte reads outside that zone. Clear
and literal write effects need no additional restriction. -/
theorem Effects.apply_congr (e : Effects) {l r : Mem} {Z : Word → Prop}
    (agree : ∀ x, ¬ Z x → l x = r x)
    (copies : ∀ c ∈ e.copies, ∀ x, ¬ Z x →
      (c.1.base.toNat ≤ x.toNat ∧ x.toNat < c.1.base.toNat + c.1.size) →
      ¬ Z (c.2 + (x - c.1.base))) :
    ∀ x, ¬ Z x → e.apply l x = e.apply r x := by
  intro x outside
  have fold {α : Type} (xs : List α) (f g : Mem → α → Mem) (a b : Mem)
      (start : a x = b x)
      (preserve : ∀ y ∈ xs, ∀ p q, p x = q x → f p y x = g q y x) :
      xs.foldl f a x = xs.foldl g b x := by
    induction xs generalizing a b with
    | nil => exact start
    | cons y ys ih =>
      exact ih _ _ (preserve y List.mem_cons_self _ _ start)
        (fun z hz => preserve z (List.mem_cons_of_mem _ hz))
  unfold apply
  refine fold e.writes writeByte writeByte _ _ ?_ ?_
  · refine fold e.copies (copyRange l) (copyRange r) _ _ ?_ ?_
    · exact fold _ _ _ _ _ (agree _ outside) (fun _ _ _ _ h => by simp [clearRange, h])
    · intro c member p q equal
      by_cases hit : inRange c.1 x
      · simpa only [copyRange, if_pos hit] using agree _ (copies c member x outside hit)
      · simpa only [copyRange, if_neg hit] using equal
  · intro w _ _ _ equal
    simp [writeByte, equal]

#print axioms Effects.frame

end NoCompiler.Deployment.Linux
