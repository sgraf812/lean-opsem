import OpSem.LCNF.Env
import OpSem.BigStep.Sub
open Lean Lean.Compiler.LCNF Relation OpSem.Contextual

namespace OpSem.LCNF

variable {Δ : Name → Option CDecl} {Γ : Name → Option LDecl} {P : Expr → Prop}

theorem Eval.cases_app {F : Expr} (hF : F.getAppFn = .const c us)
    (hd : Δ c = some (.cases np ni ks)) (hf : Eval Δ f F) (h : Apply Δ F a v) :
    ∃ a', Arg Δ ((Model.getAppArgs F).length == np + 1 + ni) a a' ∧
      (((Model.getAppArgs F).length + 1 < np + 1 + ni + 1 + ks.length ∧ v = .app F a') ∨
        ∃ x, Iota (.cases np ni ks) (.app F a') x ∧ Eval Δ x v ∧ Sub Δ x (.app f a)) := by
  cases h with
  | beta => simp [Expr.getAppFn] at hF
  | erased => simp at hF
  | value hfn hd' ha hv =>
    rw [hF] at hfn; cases hfn; rw [hd] at hd'; cases hd'
    exact ⟨_, ha, .inl ⟨by simpa using hv, rfl⟩⟩
  | const hfn hd' ha hc =>
    have hs := fun x => Sub.red (x := x) hf hfn hd' ha
    rw [hF] at hfn; cases hfn; rw [hd] at hd'; cases hd'
    cases hc with
    | delta h => cases h
    | iota h hx => exact ⟨_, ha, .inr ⟨_, h, hx, hs _ (.inr h)⟩⟩

theorem Iota.length (h : Iota (.cases np ni ks) e x) :
    (Model.getAppArgs e).length = np + 1 + ni + 1 + ks.length := by
  cases h <;> assumption

theorem Value.cases_prefix (hd : Δ c = some (.cases np ni ks)) {pre : List Expr}
    (h : pre.length ≤ np + 1 + ni) : Value Δ (Model.mkAppN (.const c us) pre) := by
  induction pre using list_snoc_induction with
  | nil => exact .const hd (by simp; omega)
  | snoc pre a ih =>
    simp only [List.length_append, List.length_singleton] at h
    rw [Model.mkAppN_snoc]
    refine .app (ih (by omega)) (Model.getAppFn_mkAppN.trans rfl) hd ?_ ?_
    · simp [Model.getAppArgs_mkAppN, Model.getAppArgs]; omega
    · simp [Model.getAppArgs_mkAppN, Model.getAppArgs, CDecl.strictAt]; omega

theorem Eval.cases_inv (hd : Δ c = some (.cases np ni ks)) (hp : pre.length = np + 1 + ni)
    (hm : ms.length ≤ ks.length)
    (h : Eval Δ (Model.mkAppN (.const c us) (pre ++ major :: ms)) v) :
    ∃ vm, Eval Δ major vm ∧
      TransGen (Sub Δ) major (Model.mkAppN (.const c us) (pre ++ major :: ms)) ∧
      ((ms.length < ks.length ∧ v = Model.mkAppN (.const c us) (pre ++ vm :: ms)) ∨
        ∃ x, Iota (.cases np ni ks) (Model.mkAppN (.const c us) (pre ++ vm :: ms)) x ∧
          Eval Δ x v ∧ Sub Δ x (Model.mkAppN (.const c us) (pre ++ major :: ms))) := by
  have hfn : ∀ {as}, (Model.mkAppN (.const c us) as).getAppFn = .const c us :=
    Model.getAppFn_mkAppN.trans rfl
  have hargs : ∀ {as}, Model.getAppArgs (Model.mkAppN (.const c us) as) = as := by
    simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
  induction ms using list_snoc_induction generalizing v with
  | nil =>
    rw [Model.mkAppN_snoc] at h ⊢
    cases h with
    | app hf ha =>
      cases Eval.of_value (Value.cases_prefix hd (by omega)) hf
      obtain ⟨a', ha', hr⟩ := Eval.cases_app hfn hd hf ha
      rw [hargs, hp, beq_self_eq_true] at ha'
      cases ha' with
      | strict ha' =>
        refine ⟨_, ha', .single (.argStrict hf hfn hd (by simp [hargs, hp, CDecl.strictAt])), ?_⟩
        rw [Model.mkAppN_snoc]
        rcases hr with ⟨hl, rfl⟩ | hr
        · rw [hargs] at hl; exact .inl ⟨by simp; omega, rfl⟩
        · exact .inr hr
  | snoc ms m ih =>
    simp only [List.length_append, List.length_singleton] at hm
    rw [← List.cons_append, ← List.append_assoc, Model.mkAppN_snoc] at h ⊢
    cases h with
    | app hf ha =>
      obtain ⟨vm, hvm, hs, hr⟩ := ih (by omega) hf
      refine ⟨vm, hvm, .tail hs .fn, ?_⟩
      rcases hr with ⟨_, rfl⟩ | ⟨x, hx, _⟩
      · obtain ⟨a', ha', hr⟩ := Eval.cases_app hfn hd hf ha
        have : ((pre ++ vm :: ms).length == np + 1 + ni) = false := by simp; omega
        rw [hargs, this] at ha'
        cases ha'
        rw [← List.cons_append, ← List.append_assoc, Model.mkAppN_snoc]
        rcases hr with ⟨hl, rfl⟩ | hr
        · rw [hargs] at hl; simp at hl; exact .inl ⟨by simp; omega, rfl⟩
        · exact .inr hr
      · have := Iota.length hx
        rw [hargs] at this; simp at this; omega

end OpSem.LCNF
