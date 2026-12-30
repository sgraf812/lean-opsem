import OpSem.Conv.Rel
open Lean

namespace OpSem.Conv

/-- The loose bound variable `i` occurs in `e`. -/
def Occurs : Nat → Expr → Prop
  | i, .bvar j => i = j
  | i, .app f a => Occurs i f ∨ Occurs i a
  | i, .lam _ t b _ => Occurs i t ∨ Occurs (i + 1) b
  | i, .forallE _ t b _ => Occurs i t ∨ Occurs (i + 1) b
  | i, .letE _ t v b _ => Occurs i t ∨ Occurs i v ∨ Occurs (i + 1) b
  | i, .mdata _ e => Occurs i e
  | i, .proj _ _ e => Occurs i e
  | _, _ => False

theorem closed_iff : Closed k e ↔ ∀ i, Occurs i e → i < k := by
  have under {k b} (ih : Closed (k + 1) b ↔ ∀ i, Occurs i b → i < k + 1) :
      Closed (k + 1) b ↔ ∀ i, Occurs (i + 1) b → i < k := by
    rw [ih]
    exact ⟨fun h i hi => Nat.lt_of_succ_lt_succ (h _ hi), fun h i hi => by
      cases i with
      | zero => omega
      | succ i => exact Nat.succ_lt_succ (h i hi)⟩
  induction e generalizing k with
  | bvar => simp [Closed, Occurs]
  | app _ _ ih₁ ih₂ => simp [Closed, Occurs, ih₁, ih₂, or_imp, forall_and]
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ =>
    simp [Closed, Occurs, ih₁, under ih₂, or_imp, forall_and]
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ => simp [Closed, Occurs, ih₁, ih₂, under ih₃, or_imp, forall_and]
  | mdata _ _ ih | proj _ _ _ ih => exact ih
  | _ => simp [Closed, Occurs]

theorem occurs_inst (hu : Closed 0 u) :
    Occurs i (Model.instantiateAt [u] k e) ↔ i < k ∧ Occurs i e ∨ k ≤ i ∧ Occurs (i + 1) e := by
  have none : ∀ i, ¬ Occurs i u := fun i h => absurd (closed_iff.1 hu i h) (by omega)
  induction e generalizing i k with
  | bvar j =>
    simp only [Model.instantiateAt]
    split
    · simp only [Occurs]; omega
    · cases h : j - k with
      | zero => simp only [List.getElem?_cons_zero, hu.lift (Nat.zero_le _), none, Occurs, false_iff]; omega
      | succ => simp only [List.getElem?_cons_succ, List.getElem?_nil, Occurs, List.length_singleton]; omega
  | app _ _ ih₁ ih₂ => simp only [Model.instantiateAt, Occurs, ih₁, ih₂]; grind
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ => simp only [Model.instantiateAt, Occurs, ih₁, ih₂]; grind
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ => simp only [Model.instantiateAt, Occurs, ih₁, ih₂, ih₃]; grind
  | mdata _ _ ih | proj _ _ _ ih => exact ih
  | _ => simp [Model.instantiateAt, Occurs]

theorem Scoped.of_occurs (h : ∀ i, Occurs i t → Occurs i e) : Scoped t e := by
  intro σs σs' hs
  induction hs generalizing t e with
  | nil => exact fun hc => closed_iff.2 fun i hi => closed_iff.1 hc i (h i hi)
  | cons hu hu' _ ih =>
    refine ih fun i => ?_
    rw [occurs_inst hu, occurs_inst hu']
    exact Or.imp (And.imp_right (h _)) (And.imp_right (h _))

theorem Scoped.arg (h : a ∈ as) : Scoped a (Model.mkAppN f as) := by
  refine .of_occurs fun i hi => ?_
  have head : ∀ {as : List Expr} {f}, Occurs i f → Occurs i (Model.mkAppN f as) := by
    intro as
    induction as with
    | nil => exact id
    | cons a as ih => exact fun h => ih (f := .app _ a) (.inl h)
  induction as generalizing f with
  | nil => cases h
  | cons b as ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact head (f := .app f a) (.inr hi)
    · exact ih (f := .app f b) h

end OpSem.Conv
