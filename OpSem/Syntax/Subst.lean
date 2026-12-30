import OpSem.Syntax.Model
open Lean

namespace OpSem

theorem list_snoc_induction {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ as a, motive as → motive (as ++ [a])) (as : List α) : motive as := by
  have : ∀ n (as : List α), as.length = n → motive as := by
    intro n
    induction n with
    | zero => intro as h; cases List.eq_nil_of_length_eq_zero h; exact nil
    | succ n ih =>
      intro as h
      rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
      · exact nil
      · rw [List.concat_eq_append] at h ⊢
        exact snoc _ _ (ih _ (by simpa using h))
  exact this _ as rfl

namespace Model

theorem liftLooseBVars_zero : liftLooseBVars s 0 e = e := by
  induction e generalizing s <;> simp_all [liftLooseBVars]

theorem instantiateAt_nil : instantiateAt [] k e = e := by
  induction e generalizing k <;> simp_all [instantiateAt]

theorem instantiateAt_lift {us vs : List Expr} :
    instantiateAt (us ++ vs) (s + d) (liftLooseBVars s (d + us.length) e) =
      instantiateAt vs (s + d) (liftLooseBVars s d e) := by
  induction e generalizing s with
  | bvar i =>
    simp only [liftLooseBVars]
    split
    · have h₁ : ¬ i + (d + us.length) < s + d := by omega
      have h₂ : ¬ i + d < s + d := by omega
      have h₃ : i + (d + us.length) - (s + d) = us.length + (i - s) := by omega
      have h₄ : i + d - (s + d) = i - s := by omega
      have h₅ : i + (d + us.length) - (us.length + vs.length) = i + d - vs.length := by omega
      have h₆ : (us ++ vs)[us.length + (i - s)]? = vs[i - s]? := by
        rw [List.getElem?_append_right (by omega)]; congr 1; omega
      simp [instantiateAt, h₁, h₂, h₃, h₄, h₅, h₆]
    · have h₁ : i < s + d := by omega
      simp [instantiateAt, h₁]
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    simp only [liftLooseBVars, instantiateAt, iht]
    rw [show s + d + 1 = (s + 1) + d by omega, ihb]
  | letE n t v b nd iht ihv ihb =>
    simp only [liftLooseBVars, instantiateAt, iht, ihv]
    rw [show s + d + 1 = (s + 1) + d by omega, ihb]
  | _ => simp_all [liftLooseBVars, instantiateAt]

theorem instantiateAt_append {us vs : List Expr} :
    instantiateAt us k (instantiateAt vs (k + us.length) e) = instantiateAt (us ++ vs) k e := by
  induction e generalizing k with
  | bvar i =>
    simp only [instantiateAt]
    by_cases h₁ : i < k
    · simp [h₁, show i < k + us.length by omega, instantiateAt]
    · by_cases h₂ : i < k + us.length
      · have h₃ : i - k < us.length := by omega
        simp [h₁, h₂, instantiateAt, List.getElem?_append_left h₃, List.getElem?_eq_getElem h₃]
      · have h₃ : us.length ≤ i - k := by omega
        rw [ite_eq_right h₂, ite_eq_right h₁, List.getElem?_append_right h₃,
          show i - k - us.length = i - (k + us.length) by omega]
        cases h : vs[i - (k + us.length)]? with
        | some v =>
          have := instantiateAt_lift (s := 0) (d := k) (us := us) (vs := []) (e := v)
          simpa [instantiateAt_nil] using this
        | none =>
          have h₄ : vs.length ≤ i - (k + us.length) := by simpa using h
          have h₅ : ¬ i - vs.length < k := by omega
          have h₆ : us.length ≤ i - vs.length - k := by omega
          simp [instantiateAt, h₅, List.getElem?_eq_none h₆]
          omega
  | lam n t b bi iht ihb | forallE n t b bi iht ihb =>
    simp only [instantiateAt, iht]
    rw [show k + us.length + 1 = (k + 1) + us.length by omega, ihb]
  | letE n t v b nd iht ihv ihb =>
    simp only [instantiateAt, iht, ihv]
    rw [show k + us.length + 1 = (k + 1) + us.length by omega, ihb]
  | _ => simp_all [instantiateAt]

theorem instantiate1_instantiateAt :
    instantiate1 (instantiateAt vs 1 b) v = instantiate b (v :: vs) :=
  instantiateAt_append (us := [v]) (k := 0)

theorem mkAppN_append : mkAppN f (as ++ bs) = mkAppN (mkAppN f as) bs := by simp [mkAppN]

theorem mkAppN_snoc : mkAppN f (as ++ [a]) = .app (mkAppN f as) a := by simp [mkAppN]

theorem getAppFn_mkAppN : (mkAppN f as).getAppFn = f.getAppFn := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem getAppArgs_mkAppN : getAppArgs (mkAppN f as) = getAppArgs f ++ as := by
  induction as generalizing f with
  | nil => simp [mkAppN]
  | cons a as ih => exact (ih (f := .app f a)).trans (by simp [getAppArgs])

theorem mkAppN_getAppArgs (h : e.getAppFn = .const c us) :
    mkAppN (.const c us) (getAppArgs e) = e := by
  induction e with
  | app f a ih _ => rw [getAppArgs, mkAppN_snoc, ih h]
  | const => cases h; rfl
  | _ => simp [Expr.getAppFn] at h

theorem instantiate_mkAppN :
    instantiate (mkAppN f as) vs = mkAppN (instantiate f vs) (as.map (instantiate · vs)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (f := .app f a)

theorem lams_snoc : lams (ts ++ [(n, t, bi)]) b = lams ts (.lam n t b bi) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [lams, ih]

theorem instantiateAt_lams : ∃ ts', ts'.length = ts.length ∧
    instantiateAt vs k (lams ts b) = lams ts' (instantiateAt vs (k + ts.length) b) := by
  induction ts generalizing k with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨n, t, bi⟩ := t
    obtain ⟨ts', h, e⟩ := ih (k := k + 1)
    refine ⟨(n, instantiateAt vs k t, bi) :: ts', by simp [h], ?_⟩
    simp only [lams, instantiateAt, e, List.length_cons]
    rw [show k + 1 + ts.length = k + (ts.length + 1) by omega]

end Model

end OpSem
