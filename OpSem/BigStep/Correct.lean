import OpSem.BigStep.Rel
import OpSem.BigStep.Interp
open Lean

namespace OpSem

section Correct
variable {Δ : Name → Option CDecl}

theorem eval_erased : eval Δ ◾ = some ◾ := by rw [eval.eq_def]; rfl

theorem apply_erased : apply Δ ◾ a = (eval Δ a).bind fun _ => some ◾ := by rw [apply.eq_def]; rfl

theorem Eval.of_eval (h : eval Δ e = some v) : Eval Δ e v := by
  refine eval.partial_correctness Δ (Eval Δ) (Apply Δ) (Call Δ) (Arg Δ) ?_ ?_ ?_ ?_ e v h
  · intro eval' apply' call' _ _ _ ihE ihA ihC e r h
    split at h
    · cases h; exact .erased
    · cases h; exact .lit
    · cases h; exact .sort
    · cases h; exact .forallE
    · cases h; exact .lam
    · exact .mdata (ihE _ _ h)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ve, h1, h2⟩ := h
      exact .letE (ihE _ _ h1) (ihE _ _ h2)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, h⟩ := h
      split at h
      · cases h; exact .constErased hd
      · split at h
        · cases h; exact .constValue hd ‹_›
        · exact .const hd (ihC _ _ _ h)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨vf, h1, h2⟩ := h
      exact .app (ihE _ _ h1) (ihA _ _ _ h2)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨vs, h1, h2⟩ := h
      split at h2
      · cases h2; exact .projErased (ihE _ _ h1)
      · split at h2
        · split at h2
          · split at h2
            · exact .proj (ihE _ _ h1) ‹_› ‹_› ‹_› h2
            · cases h2
          · cases h2
        · cases h2
    · cases h
  · intro eval' call' arg' _ _ _ ihE ihC ihArg f a r h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, h1, h2⟩ := h
      exact .beta (ihE _ _ h1) (ihE _ _ h2)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, h1, h2⟩ := h
      cases h2; exact .erased (ihE _ _ h1)
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨d, hd, a', ha, h⟩ := h
        split at h
        · cases h; exact .value ‹_› hd (ihArg _ _ _ ha) ‹_›
        · exact .const ‹_› hd (ihArg _ _ _ ha) (ihC _ _ _ h)
      · cases h
  · intro eval' _ ihE d e r h
    split at h
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
    · exact .iota (Iota.of_iota hx) (ihE _ _ h)
    · exact .delta (Delta.of_delta hx) (ihE _ _ h)
  · intro eval' _ ihE s a r h
    split at h
    · exact .strict (ihE _ _ h)
    · cases h; exact .lazy

theorem Call.valueAt : Call Δ d e v → d.valueAt (Model.getAppArgs e).length = false
  | .delta hd _ => Delta.valueAt hd
  | .iota hd _ => Iota.valueAt hd

theorem Call.not_erased : Call Δ .erased e v → False
  | .delta hd _ => nomatch hd
  | .iota hd _ => nomatch hd

mutual
theorem Eval.eval_eq : ∀ {e v}, Eval Δ e v → eval Δ e = some v
  | _, _, .erased => eval_erased
  | _, _, .lit => by simp [eval]
  | _, _, .sort => by simp [eval]
  | _, _, .forallE => by simp [eval]
  | _, _, .lam => by simp [eval]
  | _, _, .mdata h => by simp [eval, Eval.eval_eq h]
  | _, _, .letE h hb => by simp [eval, Eval.eval_eq h, Eval.eval_eq hb]
  | _, _, .constErased hd => by simp [eval, hd]
  | _, _, .constValue hd hv => by
    simp only [eval, hd, Option.bind_eq_bind, Option.bind_some]
    split
    · simp  at hv
    · simp [hv]
  | _, _, .const hd hc => by
    have hn := Call.valueAt hc
    have hc' := Call.call_eq hc
    simp only [eval, hd, Option.bind_eq_bind, Option.bind_some]
    split
    · exact (Call.not_erased hc).elim
    · simp [Model.getAppArgs] at hn; simp [hn, hc']
  | _, _, .app hf ha => by simp [eval, Eval.eval_eq hf, Apply.apply_eq ha]
  | _, _, .projErased hs => by simp [eval, Eval.eval_eq hs]; rfl
  | _, _, .proj hs hk hd hn hi => by
    simp only [eval, Eval.eval_eq hs, Option.bind_eq_bind, Option.bind_some]
    split
    · simp [Expr.getAppFn] at hk
    · simp [hk, hd, hn, hi]
termination_by structural _ _ h => h

theorem Apply.apply_eq : ∀ {f a v}, Apply Δ f a v → apply Δ f a = some v
  | _, _, _, .beta ha hb => by simp [apply, Eval.eval_eq ha, Eval.eval_eq hb]
  | _, _, _, .erased ha => by simp [apply_erased, Eval.eval_eq ha]
  | _, _, _, .value hfn hd ha hv => by
    rw [apply.eq_def]
    split
    · simp [Expr.getAppFn] at hfn
    · simp [Expr.getAppFn] at hfn
    · simp [hfn, hd, Arg.arg_eq ha, hv]
  | _, _, _, .const hfn hd ha hc => by
    have hn := Call.valueAt hc
    have hc' := Call.call_eq hc
    rw [apply.eq_def]
    split
    · simp [Expr.getAppFn] at hfn
    · simp [Expr.getAppFn] at hfn
    · simp [Model.getAppArgs] at hn; simp [hfn, hd, Arg.arg_eq ha, hn, hc']
termination_by structural _ _ _ h => h

theorem Arg.arg_eq : ∀ {s a v}, Arg Δ s a v → arg Δ s a = some v
  | _, _, _, .strict h => by simp [arg, Eval.eval_eq h]
  | _, _, _, .lazy => by simp [arg]
termination_by structural _ _ _ h => h

theorem Call.call_eq : ∀ {d e v}, Call Δ d e v → call Δ d e = some v
  | _, _, _, .delta hd he => by
    have hx := Delta.delta_eq hd
    have he := Eval.eval_eq he
    cases hd <;> simp [call, hx, he]
  | _, _, _, .iota hd he => by
    have hx := Iota.iota_eq hd
    have he := Eval.eval_eq he
    cases hd <;> simp [call, hx, he]
termination_by structural _ _ _ h => h
end

theorem eval_iff : eval Δ e = some v ↔ Eval Δ e v := ⟨Eval.of_eval, Eval.eval_eq⟩

theorem Eval.det (h₁ : Eval Δ e v) (h₂ : Eval Δ e w) : v = w := by
  rw [← eval_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

end Correct

end OpSem
