import OpSem.LCNF.Pure.Step
import OpSem.LCNF.Pure.Eval
import OpSem.Machine.Runs
open Lean Lean.Compiler.LCNF

namespace OpSem

namespace LCNF.Pure
variable {Γ : Decls}

theorem Step.det (h : Step Γ s t) (h' : Step Γ s u) : t = u := by
  cases h <;> cases h' <;> simp_all [construct]
  all_goals subst_vars; simp_all

theorem State.Final.irred : State.Final s → ¬ Step Γ s t := by rintro ⟨v, rfl⟩ h; cases h

local macro "no_step" : tactic => `(tactic|
  exact Runs.stuck (by rintro ⟨_, h⟩; cases h) (by intro _ h; cases h <;> first | (simp_all [construct]; done) | grind [construct]))

theorem runs : ∀ n,
    (∀ c σ K, Runs (Step Γ) State.Final n (.ret · K) (.eval c σ K) (eval Γ n c σ)) ∧
    (∀ e σ K, Runs (Step Γ) State.Final n (.ret · K) (.evalLet e σ K) (evalLet Γ n e σ)) ∧
    (∀ c K, Runs (Step Γ) State.Final n (.ret · K) (.const c K) (const Γ n c)) ∧
    (∀ f a K, Runs (Step Γ) State.Final n (.ret · K) (.ret a (.fn f :: K)) (apply Γ n f a)) ∧
    (∀ f vs K, Runs (Step Γ) State.Final n (.ret · K) (.ret f (vs.map .arg ++ K)) (applyN Γ n f vs)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ => .zero, fun _ _ _ => .zero, fun _ _ => .zero, fun _ _ _ => .zero, fun _ _ _ => .zero⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih
    refine ⟨fun c σ K => ?_, fun e σ K => ?_, fun c K => ?_, fun f a K => ?_, fun f as K => ?_⟩
    · rw [eval.eq_def]; dsimp only
      split
      · exact .step .letE (.bind (h₂ ..) fun v => .trans ⟨1, .head .zeta .refl⟩ (h₁ ..))
      · exact .step .fun (h₁ ..)
      · exact .step .jp (h₁ ..)
      · rename_i j as
        match h : σ j with
        | none | some .erased | some (.lit _) | some (.data ..) | some (.pap ..) => no_step
        | some (.clo σ' (ps, b)) =>
        match h' : Env.args σ as with
        | none => no_step
        | some vs =>
          simp only [Run.lift_some, Run.ok_bind]
          split
          · exact .step (.jmp h h' ‹_›) (h₁ ..)
          · no_step
      · rename_i T _ x alts
        match h : σ x with
        | none => no_step
        | some v =>
        match hv : view (Γ.ctors T) v with
        | none => simp only [hv, Run.lift_some, Run.lift_none, Run.ok_bind, Run.stuck_bind]; no_step
        | some (k, vs) =>
        match ha : altFor k alts.toList with
        | none => simp only [hv, ha, Run.lift_some, Run.lift_none, Run.ok_bind, Run.stuck_bind]; no_step
        | some (ps, b) =>
          simp only [hv, ha, Run.lift_some, Run.ok_bind]
          exact .step (.iota h hv ha) (h₁ ..)
      · rename_i x
        match h : σ x with
        | none => no_step
        | some v => exact .step (.return h) .ret
      · no_step
    · rw [evalLet.eq_def]; dsimp only
      split
      · exact .step .erased .ret
      · exact .step .lit .ret
      · rename_i i x
        match h : σ x with
        | none => no_step
        | some v =>
        match h' : field i v with
        | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
        | some w => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.proj h h') .ret
      · rename_i f as
        match h : σ f with
        | none => no_step
        | some v =>
        match h' : Env.args σ as with
        | none => no_step
        | some vs => exact .step (.app h h') (h₅ ..)
      · rename_i c us as
        match h' : Env.args σ as with
        | none => no_step
        | some vs =>
          show Runs _ _ _ _ _ (const Γ n c >>= fun f => applyN Γ n f vs)
          exact .step (.constApp h') (.bind (h₃ ..) fun f => h₅ ..)
    · rw [const.eq_def]; dsimp only
      match h : Γ.decl c with
      | none => no_step
      | some (.defn ([], b)) => exact .step (.delta h) (h₁ ..)
      | some (.defn (p :: ps, b)) => exact .step (.lam h) .ret
      | some (.ctor p f) =>
        match h' : construct (.ctor p f) c [] with
        | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
        | some v => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.const h h') .ret
      | some (.prim p f) =>
        match h' : construct (.prim p f) c [] with
        | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
        | some v => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.const h h') .ret
    · rw [apply.eq_def]; dsimp only
      split
      · exact .step .appErased .ret
      · exact .step .beta (h₁ ..)
      · rename_i σ p ps b hne
        match ps with
        | [] => exact (hne rfl).elim
        | q :: ps => exact .step .more .ret
      · rename_i c as
        match h : Γ.decl c with
        | none => no_step
        | some d =>
          match h' : construct d c (as ++ [a]) with
          | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
          | some v => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.pap h h') .ret
      · no_step
    · rw [applyN.eq_def]; dsimp only
      split
      · exact .ret
      · exact .step .arg (.bind (h₄ ..) fun g => h₅ ..)

theorem steps_iff : Steps (Step Γ) (.init c) (.ret v []) ↔ ∃ n, const Γ n c = .ok v :=
  Runs.ok_iff (R := Step Γ) (F := State.Final) (k := (State.ret · [])) Step.det State.Final.irred (fun _ => ⟨_, rfl⟩) (fun h => (State.ret.inj h).1) fun n => (runs n).2.2.1 c []
theorem safe_iff : Safe (Step Γ) State.Final (.init c) ↔ ∀ n, const Γ n c ≠ .stuck :=
  Runs.safe_iff (R := Step Γ) (F := State.Final) (k := (State.ret · [])) Step.det State.Final.irred (fun _ => ⟨_, rfl⟩) fun n => (runs n).2.2.1 c []
end LCNF.Pure

end OpSem
