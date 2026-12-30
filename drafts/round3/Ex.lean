import D3
open Lean
namespace OpSem.Conv
open OpSem.Contextual OpSem.LCNF

def idE (a : Expr) : Expr := .app (.lam `y ◾ (.bvar 0) .default) a
def one : Expr := .lit (.natVal 1)

theorem applyArg (hp : Δ `P = some (.ctor 0 2)) (hf : vf.getAppFn = .const `P []) (h : ApplyN Δ i vf a v) :
    ∃ j w, j ≤ i ∧ EvalN Δ j a w ∧ (v = .app vf w ∨ 2 ≤ (Model.getAppArgs vf).length) := by
  have nc : ∀ {j e v}, ¬ CallN Δ j (.ctor 0 2) e v := by
    intro j e v h; cases h with
    | delta h => cases h
    | iota h => cases h
  cases h with
  | beta => simp [Expr.getAppFn] at hf
  | erased => exact absurd hf (by intro h; cases h)
  | value h hd ha => rw [hf] at h; cases h; rw [hp] at hd; cases hd; cases ha with
    | strict ha => exact ⟨_, _, Nat.le_refl _, ha, .inl rfl⟩
  | const h hd _ hc => rw [hf] at h; cases h; rw [hp] at hd; cases hd; exact absurd hc nc

theorem pairInv (hp : Δ `P = some (.ctor 0 2)) (h : EvalN Δ n (.app (.app (.const `P []) a) b) v) :
    ∃ i j w u, EvalN Δ i a w ∧ EvalN Δ j b u ∧ i + j + 2 ≤ n := by
  cases h with
  | app h₁ h₂ => cases h₁ with
    | app h₀ h₁ =>
      cases h₀ with
      | constErased h => rw [hp] at h; cases h
      | const h h' => rw [hp] at h; cases h; cases h' with
        | delta h => cases h
        | iota h => cases h
      | constValue =>
        obtain ⟨i, w, hi, ha, rfl | h⟩ := applyArg hp rfl h₁
        · obtain ⟨j, u, hj, hb, _⟩ := applyArg hp rfl h₂
          exact ⟨i, j, w, u, ha, hb, by omega⟩
        · simp [Model.getAppArgs] at h

/-! O3, second rule: β with an unevaluated argument. -/
/-- `(fun x z => x) (id 1)` gives `fun z => 1`; `fun z => id 1` does not. -/
theorem o3_value : Eval Δ (.app (.lam `x ◾ (.lam `z ◾ (.bvar 1) .default) .default) (idE one)) (.lam `z ◾ one .default) ∧
    ¬ Eval Δ (.lam `z ◾ (idE one) .default) (.lam `z ◾ one .default) := by
  refine ⟨.app .lam (.beta (.app .lam (.beta .lit .lit)) .lam), ?_⟩
  intro h; cases h

/-- `(fun x => (x, x)) (id (id 1))` has cost 5; `(id (id 1), id (id 1))` has cost at least 6. -/
theorem o3_cost (hp : Δ `P = some (.ctor 0 2)) :
    EvalN Δ 5 (.app (.lam `x ◾ (.app (.app (.const `P []) (.bvar 0)) (.bvar 0)) .default) (idE (idE one)))
      (.app (.app (.const `P []) one) one) ∧
    ∀ m v, EvalN Δ m (.app (.app (.const `P []) (idE (idE one))) (idE (idE one))) v → 6 ≤ m := by
  have hid : ∀ {a m v}, EvalN Δ m (idE a) v → ∃ i w, EvalN Δ i a w ∧ i + 1 ≤ m := by
    intro a m v h
    cases h with
    | app h₁ h₂ => cases h₁; cases h₂ with
      | beta h _ => exact ⟨_, _, h, by omega⟩
      | value h | const h => simp [Expr.getAppFn] at h
  have hid2 : ∀ {m v}, EvalN Δ m (idE (idE one)) v → 2 ≤ m := by
    intro m v h
    obtain ⟨_, _, h, hm⟩ := hid h
    obtain ⟨_, _, h, hm'⟩ := hid h
    omega
  constructor
  · have hv : ∀ {n}, n ≤ 2 → (CDecl.ctor 0 2).valueAt n = true := by intro n h; simp; omega
    have h1 : EvalN Δ 1 (idE one) one := .app (i := 0) (j := 0) .lam (.beta (i := 0) (j := 0) .lit .lit)
    have h2 : EvalN Δ 2 (idE (idE one)) one := .app (i := 0) (j := 1) .lam (.beta (i := 1) (j := 0) h1 .lit)
    exact .app (i := 0) (j := 4) .lam (.beta (i := 2) (j := 2) h2
      (.app (i := 1) (j := 0) (.app (i := 0) (j := 0) (.constValue hp (hv (by omega)))
        (.value rfl hp (.strict .lit) (hv (by simp [Model.getAppArgs]))))
        (.value rfl hp (.strict .lit) (hv (by simp [Model.getAppArgs])))))
  · intro m v h
    obtain ⟨_, _, _, _, h₁, h₂, h⟩ := pairInv hp h
    have := hid2 h₁
    have := hid2 h₂
    omega

/-- `(s, fun z => s)` and `let y := s; (y, fun z => y)`. -/
theorem share_under_lam (hp : Δ `P = some (.ctor 0 2)) (hs : Closed 0 s) (hss : Conv Δ Δ' s s') :
    Conv Δ Δ' (.app (.app (.const `P []) s) (.lam `z ◾ s .default))
      (.letE `y ◾ s' (.app (.app (.const `P []) (.bvar 0)) (.lam `z ◾ (.bvar 1) .default)) false) := by
  have hc : ∀ σs, substs σs s = s := by
    intro σs; induction σs with
    | nil => rfl
    | cons σ σs ih => simp only [substs, List.foldl_cons, hs.inst (Nat.zero_le _)]; exact ih
  have hP : ∀ σs a b, ∃ b', substs σs (.app (.app (.const `P []) a) b) = .app (.app (.const `P []) (substs σs a)) b' := by
    intro σs; induction σs with
    | nil => intro a b; exact ⟨b, rfl⟩
    | cons σ σs ih => intro a b; exact ih _ _
  have h := Conv.share (Δ := Δ) (Δ' := Δ') (n := `y) (t := ◾) (nd := false) (s := s) (s' := s')
    (b := .app (.app (.const `P []) (.bvar 0)) (.lam `z ◾ (.bvar 1) .default)) (b' := .app (.app (.const `P []) (.bvar 0)) (.lam `z ◾ (.bvar 1) .default))
    (by intro i h; cases h) ?_ (.app (.app .const .bvar) (.lam .bvar)) hss
  · simpa [Model.instantiateAt, hs.lift (Nat.zero_le _), show Model.instantiateAt [s] 0 ◾ = ◾ from rfl] using h
  · intro σs hcl
    rw [hc]
    refine ⟨hs, fun n v h => ?_⟩
    obtain ⟨b', h'⟩ := hP σs s (.lam `z ◾ s .default)
    have e : Model.instantiateAt [s] 0 (.app (.app (.const `P []) (.bvar 0)) (.lam `z ◾ (.bvar 1) .default)) =
      .app (.app (.const `P []) s) (.lam `z ◾ s .default) := by
        simp [Model.instantiateAt, hs.lift (Nat.zero_le _), show Model.instantiateAt [s] 0 ◾ = ◾ from rfl]
    rw [e, h', hc] at h
    obtain ⟨i, j, w, u, ha, _, hi⟩ := pairInv hp h
    exact ⟨i, w, by omega, ha⟩
#print axioms o3_value
#print axioms o3_cost
#print axioms share_under_lam
end OpSem.Conv
