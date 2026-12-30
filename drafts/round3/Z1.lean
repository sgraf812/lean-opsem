import OpSem
open Lean
namespace OpSem.Conv
open OpSem.Contextual OpSem.LCNF
variable {Δ Δ' : Name → Option CDecl}

/-! ### Closed terms -/
def Closed : Nat → Expr → Prop
  | k, .bvar i => i < k
  | k, .app f a => Closed k f ∧ Closed k a
  | k, .lam _ t b _ => Closed k t ∧ Closed (k + 1) b
  | k, .forallE _ t b _ => Closed k t ∧ Closed (k + 1) b
  | k, .letE _ t v b _ => Closed k t ∧ Closed k v ∧ Closed (k + 1) b
  | k, .mdata _ e => Closed k e
  | k, .proj _ _ e => Closed k e
  | _, _ => True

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

/-- Substitution of closed terms commutes with the instantiation of an inner variable. -/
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

/-! ### Cost of an evaluation -/
section
variable (Δ : Name → Option CDecl)
mutual
inductive EvalN : Nat → Expr → Expr → Prop
  | erased : EvalN 0 ◾ ◾
  | lit : EvalN 0 (.lit l) (.lit l)
  | sort : EvalN 0 (.sort u) (.sort u)
  | forallE : EvalN 0 (.forallE n t b bi) (.forallE n t b bi)
  | lam : EvalN 0 (.lam n t b bi) (.lam n t b bi)
  | mdata : EvalN i e v → EvalN (i + 1) (.mdata m e) v
  | letE : EvalN i e ve → EvalN j (Model.instantiate1 b ve) v → EvalN (i + j + 1) (.letE n t e b nd) v
  | constErased : Δ c = some .erased → EvalN 0 (.const c us) ◾
  | constValue : Δ c = some d → d.valueAt 0 = true → EvalN 0 (.const c us) (.const c us)
  | const : Δ c = some d → CallN i d (.const c us) v → EvalN (i + 1) (.const c us) v
  | app : EvalN i f vf → ApplyN j vf a v → EvalN (i + j + 1) (.app f a) v
  | projErased : EvalN i s ◾ → EvalN (i + 1) (.proj S k s) ◾
  | proj : EvalN i s vs → vs.getAppFn = .const k us → Δ k = some (.ctor np nf) →
      (Model.getAppArgs vs)[np + m]? = some v → EvalN (i + 1) (.proj S m s) v
inductive ApplyN : Nat → Expr → Expr → Expr → Prop
  | beta : EvalN i a va → EvalN j (Model.instantiate1 b va) v → ApplyN (i + j) (.lam n t b bi) a v
  | erased : EvalN i a va → ApplyN i ◾ a ◾
  | value : vf.getAppFn = .const c us → Δ c = some d →
      ArgN i (d.strictAt (Model.getAppArgs vf).length) a a' →
      d.valueAt ((Model.getAppArgs vf).length + 1) = true → ApplyN i vf a (.app vf a')
  | const : vf.getAppFn = .const c us → Δ c = some d →
      ArgN i (d.strictAt (Model.getAppArgs vf).length) a a' → CallN j d (.app vf a') v →
      ApplyN (i + j) vf a v
inductive ArgN : Nat → Bool → Expr → Expr → Prop
  | strict : EvalN i a v → ArgN i true a v
  | lazy : ArgN 0 false a a
inductive CallN : Nat → CDecl → Expr → Expr → Prop
  | delta : Delta d e x → EvalN i x v → CallN i d e v
  | iota : Iota d e x → EvalN i x v → CallN i d e v
end
end

mutual
theorem EvalN.of : ∀ {e v}, Eval Δ e v → ∃ n, EvalN Δ n e v
  | _, _, .erased => ⟨_, .erased⟩
  | _, _, .lit => ⟨_, .lit⟩
  | _, _, .sort => ⟨_, .sort⟩
  | _, _, .forallE => ⟨_, .forallE⟩
  | _, _, .lam => ⟨_, .lam⟩
  | _, _, .mdata h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .mdata h⟩
  | _, _, .letE h h' => let ⟨_, h⟩ := EvalN.of h; let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .letE h h'⟩
  | _, _, .constErased h => ⟨_, .constErased h⟩
  | _, _, .constValue h h' => ⟨_, .constValue h h'⟩
  | _, _, .const h h' => let ⟨_, h'⟩ := CallN.of h'; ⟨_, .const h h'⟩
  | _, _, .app h h' => let ⟨_, h⟩ := EvalN.of h; let ⟨_, h'⟩ := ApplyN.of h'; ⟨_, .app h h'⟩
  | _, _, .projErased h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .projErased h⟩
  | _, _, .proj h h₁ h₂ h₃ => let ⟨_, h⟩ := EvalN.of h; ⟨_, .proj h h₁ h₂ h₃⟩
termination_by structural _ _ h => h
theorem ApplyN.of : ∀ {f a v}, Apply Δ f a v → ∃ n, ApplyN Δ n f a v
  | _, _, _, .beta h h' => let ⟨_, h⟩ := EvalN.of h; let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .beta h h'⟩
  | _, _, _, .erased h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .erased h⟩
  | _, _, _, .value h₁ h₂ h h₃ => let ⟨_, h⟩ := ArgN.of h; ⟨_, .value h₁ h₂ h h₃⟩
  | _, _, _, .const h₁ h₂ h h' => let ⟨_, h⟩ := ArgN.of h; let ⟨_, h'⟩ := CallN.of h'; ⟨_, .const h₁ h₂ h h'⟩
termination_by structural _ _ _ h => h
theorem ArgN.of : ∀ {s a a'}, Arg Δ s a a' → ∃ n, ArgN Δ n s a a'
  | _, _, _, .strict h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .strict h⟩
  | _, _, _, .lazy => ⟨_, .lazy⟩
termination_by structural _ _ _ h => h
theorem CallN.of : ∀ {d e v}, Call Δ d e v → ∃ n, CallN Δ n d e v
  | _, _, _, .delta h h' => let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .delta h h'⟩
  | _, _, _, .iota h h' => let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .iota h h'⟩
termination_by structural _ _ _ h => h
end

mutual
theorem EvalN.eval : ∀ {n e v}, EvalN Δ n e v → Eval Δ e v
  | _, _, _, .erased => .erased
  | _, _, _, .lit => .lit
  | _, _, _, .sort => .sort
  | _, _, _, .forallE => .forallE
  | _, _, _, .lam => .lam
  | _, _, _, .mdata h => .mdata h.eval
  | _, _, _, .letE h h' => .letE h.eval h'.eval
  | _, _, _, .constErased h => .constErased h
  | _, _, _, .constValue h h' => .constValue h h'
  | _, _, _, .const h h' => .const h h'.call
  | _, _, _, .app h h' => .app h.eval h'.apply
  | _, _, _, .projErased h => .projErased h.eval
  | _, _, _, .proj h h₁ h₂ h₃ => .proj h.eval h₁ h₂ h₃
termination_by structural _ _ _ h => h
theorem ApplyN.apply : ∀ {n f a v}, ApplyN Δ n f a v → Apply Δ f a v
  | _, _, _, _, .beta h h' => .beta h.eval h'.eval
  | _, _, _, _, .erased h => .erased h.eval
  | _, _, _, _, .value h₁ h₂ h h₃ => .value h₁ h₂ h.arg h₃
  | _, _, _, _, .const h₁ h₂ h h' => .const h₁ h₂ h.arg h'.call
termination_by structural _ _ _ _ h => h
theorem ArgN.arg : ∀ {n s a a'}, ArgN Δ n s a a' → Arg Δ s a a'
  | _, _, _, _, .strict h => .strict h.eval
  | _, _, _, _, .lazy => .lazy
termination_by structural _ _ _ _ h => h
theorem CallN.call : ∀ {n d e v}, CallN Δ n d e v → Call Δ d e v
  | _, _, _, _, .delta h h' => .delta h h'.eval
  | _, _, _, _, .iota h h' => .iota h h'.eval
termination_by structural _ _ _ _ h => h
end

/-- A strict component of a constructor value costs at most as much as the value. -/
theorem EvalN.component (hv : Value Δ vs) (h : EvalN Δ n vs vs) (hfn : vs.getAppFn = .const k us)
    (hd : Δ k = some (.ctor np nf)) {i : Nat} (hi : (Model.getAppArgs vs)[i]? = some v) :
    ∃ m, m ≤ n ∧ EvalN Δ m v v := by
  induction hv generalizing n i with
  | @app f c us' d' a hvf hf hd' hval ha ih =>
    simp only [Expr.getAppFn] at hfn
    rw [hf] at hfn; cases hfn; rw [hd] at hd'; cases hd'
    cases h with
    | app h₁ h₂ =>
      cases Eval.of_value hvf h₁.eval
      cases h₂ with
      | value hf₂ hd₂ h₂ _ =>
        rw [hf] at hf₂; cases hf₂; rw [hd] at hd₂; cases hd₂
        cases h₂ with
        | strict h₂ =>
          simp only [Model.getAppArgs] at hi
          rcases Nat.lt_or_ge i (Model.getAppArgs f).length with hl | hl
          · rw [List.getElem?_append_left hl] at hi
            obtain ⟨m, hm, h⟩ := ih h₁ hf hi
            exact ⟨m, by omega, h⟩
          · rw [List.getElem?_append_right hl] at hi
            cases hj : i - (Model.getAppArgs f).length with
            | zero => rw [hj] at hi; cases hi; exact ⟨_, by omega, h₂⟩
            | succ => rw [hj] at hi; simp at hi
      | const hf₂ hd₂ _ hc =>
        rw [hf] at hf₂; cases hf₂; rw [hd] at hd₂; cases hd₂
        cases hc with | delta h => cases h | iota h => cases h
      | beta => simp [Expr.getAppFn] at hf
  | _ => simp_all [Model.getAppArgs, Expr.getAppFn]

mutual
/-- The value of `e` costs at most as much as `e`. -/
theorem EvalN.result : ∀ {n e v}, EvalN Δ n e v → ∃ m, m ≤ n ∧ EvalN Δ m v v
  | _, _, _, .erased => ⟨_, Nat.le_refl _, .erased⟩
  | _, _, _, .lit => ⟨_, Nat.le_refl _, .lit⟩
  | _, _, _, .sort => ⟨_, Nat.le_refl _, .sort⟩
  | _, _, _, .forallE => ⟨_, Nat.le_refl _, .forallE⟩
  | _, _, _, .lam => ⟨_, Nat.le_refl _, .lam⟩
  | _, _, _, .mdata h => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, .letE _ h => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, .constErased _ => ⟨_, Nat.le_refl _, .erased⟩
  | _, _, _, .constValue h h' => ⟨_, Nat.le_refl _, .constValue h h'⟩
  | _, _, _, .const _ h => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, .app h h' =>
    let ⟨_, hi, h⟩ := h.result
    let ⟨m, hm, h⟩ := h'.result h
    ⟨m, by omega, h⟩
  | _, _, _, .projErased _ => ⟨0, by omega, .erased⟩
  | _, _, _, .proj h hfn hd hi =>
    let ⟨_, hj, h'⟩ := h.result
    let ⟨m, hm, h⟩ := EvalN.component (Contextual.Eval.value h.eval) h' hfn hd hi
    ⟨m, by omega, h⟩
termination_by structural _ _ _ h => h
theorem ApplyN.result : ∀ {n f a v i}, ApplyN Δ n f a v → EvalN Δ i f f → ∃ m, m ≤ i + n + 1 ∧ EvalN Δ m v v
  | _, _, _, _, _, .beta _ h, _ => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, _, _, .erased _, _ => ⟨0, by omega, .erased⟩
  | _, _, _, _, _, .value h₁ h₂ h h₃, hf =>
    let ⟨_, hm, h⟩ := h.result
    ⟨_, by omega, .app hf (.value h₁ h₂ h h₃)⟩
  | _, _, _, _, _, .const _ _ _ h, _ => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
termination_by structural _ _ _ _ _ h => h
theorem ArgN.result : ∀ {n s a a'}, ArgN Δ n s a a' → ∃ m, m ≤ n ∧ ArgN Δ m s a' a'
  | _, _, _, _, .strict h => let ⟨m, hm, h⟩ := h.result; ⟨m, hm, .strict h⟩
  | _, _, _, _, .lazy => ⟨0, by omega, .lazy⟩
termination_by structural _ _ _ _ h => h
theorem CallN.result : ∀ {n d e v}, CallN Δ n d e v → ∃ m, m ≤ n ∧ EvalN Δ m v v
  | _, _, _, _, .delta _ h => h.result
  | _, _, _, _, .iota _ h => h.result
termination_by structural _ _ _ _ h => h
end

#print axioms EvalN.result
#print axioms inst_inst
end OpSem.Conv
