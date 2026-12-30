import OpSem.Syntax.Subst
open Lean

namespace OpSem

/-- `Closed k e`: each loose bound variable of `e` is less than `k`. -/
def Closed : Nat → Expr → Prop
  | k, .bvar i => i < k
  | k, .app f a => Closed k f ∧ Closed k a
  | k, .lam _ t b _ => Closed k t ∧ Closed (k + 1) b
  | k, .forallE _ t b _ => Closed k t ∧ Closed (k + 1) b
  | k, .letE _ t v b _ => Closed k t ∧ Closed k v ∧ Closed (k + 1) b
  | k, .mdata _ e => Closed k e
  | k, .proj _ _ e => Closed k e
  | _, _ => True

@[simp] theorem Closed.erased : Closed k ◾ := trivial

theorem Closed.mono (h : Closed k e) (hk : k ≤ j) : Closed j e := by
  induction e generalizing k j with
  | bvar => simp_all [Closed]; omega
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hk, ih₂ h.2 hk⟩
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hk, ih₂ h.2 (by omega)⟩
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1 hk, ih₂ h.2.1 hk, ih₃ h.2.2 (by omega)⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih (k := k) h hk
  | _ => trivial

theorem Closed.lift (h : Closed k e) (hk : k ≤ s) : Model.liftLooseBVars s d e = e := by
  induction e generalizing k s with
  | bvar => simp_all [Closed, Model.liftLooseBVars]; omega
  | app _ _ ih₁ ih₂ => simp [Model.liftLooseBVars, ih₁ h.1 hk, ih₂ h.2 hk]
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ =>
    simp [Model.liftLooseBVars, ih₁ h.1 hk, ih₂ h.2 (Nat.succ_le_succ hk)]
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [Model.liftLooseBVars, ih₁ h.1 hk, ih₂ h.2.1 hk, ih₃ h.2.2 (Nat.succ_le_succ hk)]
  | mdata _ _ ih | proj _ _ _ ih => simp [Model.liftLooseBVars, ih (k := k) h hk]
  | _ => rfl

theorem Closed.inst (h : Closed k e) (hk : k ≤ j) : Model.instantiateAt us j e = e := by
  induction e generalizing k j with
  | bvar => simp_all [Closed, Model.instantiateAt]; omega
  | app _ _ ih₁ ih₂ => simp [Model.instantiateAt, ih₁ h.1 hk, ih₂ h.2 hk]
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ =>
    simp [Model.instantiateAt, ih₁ h.1 hk, ih₂ h.2 (Nat.succ_le_succ hk)]
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [Model.instantiateAt, ih₁ h.1 hk, ih₂ h.2.1 hk, ih₃ h.2.2 (Nat.succ_le_succ hk)]
  | mdata _ _ ih | proj _ _ _ ih => simp [Model.instantiateAt, ih (k := k) h hk]
  | _ => rfl

theorem Closed.instantiateAt (h : Closed (k + us.length) e) (hu : ∀ u ∈ us, Closed 0 u) :
    Closed k (Model.instantiateAt us k e) := by
  induction e generalizing k with
  | bvar i =>
    simp only [Closed] at h
    simp only [Model.instantiateAt]
    split
    · simpa [Closed]
    · rw [List.getElem?_eq_getElem (by omega)]
      have := hu _ (List.getElem_mem (l := us) (n := i - k) (by omega))
      simp only [this.lift (Nat.zero_le _)]
      exact this.mono (Nat.zero_le _)
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ (k := k + 1) (by have := h.2; rwa [show k + us.length + 1 = k + 1 + us.length by omega] at this)⟩
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ (k := k + 1) (by have := h.2.2; rwa [show k + us.length + 1 = k + 1 + us.length by omega] at this)⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih (k := k) h
  | _ => trivial

theorem inst_inst {us : List Expr} (hu : ∀ u ∈ us, Closed 0 u) :
    Model.instantiateAt us (j + k) (Model.instantiateAt [t] j b) =
      Model.instantiateAt [Model.instantiateAt us k t] j (Model.instantiateAt us (j + k + 1) b) := by
  have lift_inst : ∀ (j : Nat) (t : Expr) s, Model.instantiateAt us (s + j + k) (Model.liftLooseBVars s j t) =
      Model.liftLooseBVars s j (Model.instantiateAt us (s + k) t) := by
    intro j t
    induction t with
    | bvar i =>
      intro s
      simp only [Model.liftLooseBVars, Model.instantiateAt]
      by_cases h₁ : s ≤ i
      · by_cases h₂ : i < s + k
        · simp [h₁, h₂, Model.instantiateAt, Model.liftLooseBVars, show i + j < s + j + k by omega]
        · simp only [h₁, h₂, Model.instantiateAt, ite_true, ite_false, show ¬ i + j < s + j + k by omega,
            show i + j - (s + j + k) = i - (s + k) by omega]
          cases h : us[i - (s + k)]? with
          | some v =>
            have := hu v (List.mem_of_getElem? h)
            simp [this.lift]
          | none =>
            have : us.length ≤ i - (s + k) := by simpa using h
            simp [Model.liftLooseBVars, show s ≤ i - us.length by omega]; omega
      · simp [h₁, show i < s + j + k by omega, show i < s + k by omega, Model.instantiateAt, Model.liftLooseBVars]
    | app _ _ ih₁ ih₂ => intro s; simp [Model.liftLooseBVars, Model.instantiateAt, ih₁, ih₂]
    | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ =>
      intro s
      have := ih₂ (s + 1)
      rw [show s + 1 + j + k = s + j + k + 1 by omega, show s + 1 + k = s + k + 1 by omega] at this
      simp [Model.liftLooseBVars, Model.instantiateAt, ih₁, this]
    | letE _ _ _ _ _ ih₁ ih₂ ih₃ =>
      intro s
      have := ih₃ (s + 1)
      rw [show s + 1 + j + k = s + j + k + 1 by omega, show s + 1 + k = s + k + 1 by omega] at this
      simp [Model.liftLooseBVars, Model.instantiateAt, ih₁, ih₂, this]
    | mdata _ _ ih | proj _ _ _ ih => intro s; simp [Model.liftLooseBVars, Model.instantiateAt, ih]
    | _ => intro s; rfl
  induction b generalizing j with
  | bvar i =>
    by_cases h₁ : i < j
    · simp [Model.instantiateAt, h₁, show i < j + k by omega, show i < j + k + 1 by omega]
    · by_cases h₂ : i = j
      · subst h₂
        have := lift_inst i t 0
        simpa [Model.instantiateAt, show i < i + k + 1 by omega] using this
      · have h₃ : ∃ m, i - j = m + 1 := ⟨i - j - 1, by omega⟩
        obtain ⟨m, hm⟩ := h₃
        by_cases h₄ : i < j + k + 1
        · simp [Model.instantiateAt, h₁, hm, h₄, show i - 1 < j + k by omega]
        · have h₅ : i - 1 - (j + k) = i - (j + k + 1) := by omega
          simp only [Model.instantiateAt, h₁, hm, h₄, ite_false, List.getElem?_cons_succ, List.getElem?_nil,
            List.length_singleton, show ¬ i - 1 < j + k by omega, h₅]
          cases h : us[i - (j + k + 1)]? with
          | some v =>
            have := hu v (List.mem_of_getElem? h)
            simp only [this.lift (Nat.zero_le _), this.inst (Nat.zero_le _)]
          | none =>
            have : us.length ≤ i - (j + k + 1) := by simpa using h
            have h₆ : ∃ m, i - us.length - j = m + 1 := ⟨i - us.length - j - 1, by omega⟩
            obtain ⟨m', hm'⟩ := h₆
            simp [Model.instantiateAt, show ¬ i - us.length < j by omega, hm']; omega
  | app _ _ ih₁ ih₂ => simp [Model.instantiateAt, ih₁, ih₂]
  | lam _ _ _ _ ih₁ ih₂ | forallE _ _ _ _ ih₁ ih₂ =>
    have := ih₂ (j := j + 1)
    rw [show j + 1 + k = j + k + 1 by omega] at this
    simp [Model.instantiateAt, ih₁, this]
  | letE _ _ _ _ _ ih₁ ih₂ ih₃ =>
    have := ih₃ (j := j + 1)
    rw [show j + 1 + k = j + k + 1 by omega] at this
    simp [Model.instantiateAt, ih₁, ih₂, this]
  | mdata _ _ ih | proj _ _ _ ih => simp [Model.instantiateAt, ih]
  | _ => rfl

def ArgsClosed (e : Expr) : Prop := ∀ a ∈ Model.getAppArgs e, Closed 0 a

theorem Closed.args (h : Closed 0 e) : ArgsClosed e := by
  induction e with
  | app f a ihf _ =>
    intro x hx
    simp only [Model.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf h.1 x hx
    · exact h.2
  | _ => intro x hx; simp [Model.getAppArgs] at hx

theorem Closed.mkAppN (hf : Closed 0 f) (h : ∀ a ∈ as, Closed 0 a) : Closed 0 (Model.mkAppN f as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (f := .app f a) ⟨hf, h a (by simp)⟩ fun x hx => h x (by simp [hx])

theorem Closed.of_mkAppN : ∀ {as : List Expr} {f}, Closed k (Model.mkAppN f as) → Closed k f ∧ ∀ a ∈ as, Closed k a
  | [], _, h => ⟨h, by simp⟩
  | a :: as, f, h => by
    obtain ⟨h₁, h₂⟩ := Closed.of_mkAppN (f := .app f a) (as := as) h
    exact ⟨h₁.1, by simpa using ⟨h₁.2, h₂⟩⟩

theorem closed_inst (hb : Closed 1 b) (hu : Closed 0 u) : Closed 0 (Model.instantiateAt [u] 0 b) :=
  .instantiateAt (us := [u]) hb (by simpa)

end OpSem
