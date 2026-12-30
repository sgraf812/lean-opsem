import OpSem.Expr.Step
import OpSem.Expr.Eval
import OpSem.Machine.Runs
open Lean

namespace OpSem

namespace Expr
variable {Δ : Decls}

theorem Decls.elimApp?_eq_none {e : Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) : Δ.elimApp? e = none := by
  unfold Decls.elimApp?
  split
  · exact absurd ‹_› (h _ _)
  · rfl

theorem Decls.elimApp?_const : Δ.elimApp? (.const c us) = none := by
  have : (Expr.const c us).getAppArgs.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList]
    rfl
  simp [Decls.elimApp?, Lean.Expr.getAppFn, this]

local macro "no_elim" : tactic => `(tactic| exact Decls.elimApp?_eq_none (by intro _ _; simp [Lean.Expr.getAppFn]))

theorem Step.det (h : Step Δ s t) (h' : Step Δ s u) : t = u := by
  have := @Decls.elimApp?_const Δ
  have a {i} : Δ.elimApp? (.bvar i) = none := by no_elim
  have b {i} : Δ.elimApp? (.fvar i) = none := by no_elim
  have c {i} : Δ.elimApp? (.lit i) = none := by no_elim
  have d {i j k l} : Δ.elimApp? (.lam i j k l) = none := by no_elim
  have e {i} : Δ.elimApp? (.sort i) = none := by no_elim
  have f {i j k l} : Δ.elimApp? (.forallE i j k l) = none := by no_elim
  have g {i} : Δ.elimApp? (.mvar i) = none := by no_elim
  have h {i j} : Δ.elimApp? (.mdata i j) = none := by no_elim
  have i {i j k l m} : Δ.elimApp? (.letE i j k l m) = none := by no_elim
  have j {i j k} : Δ.elimApp? (.proj i j k) = none := by no_elim
  cases ‹Step Δ s t› <;> cases h' <;> simp_all [construct]
  all_goals first | (rename Bool => nd; cases nd <;> simp_all; done) | (subst_vars; simp_all)

theorem State.Final.irred : State.Final s → ¬ Step Δ s t := by rintro ⟨v, rfl⟩ h; cases h

local macro "no_step" : tactic => `(tactic|
  exact Runs.stuck (by rintro ⟨_, h⟩; cases h) (by intro _ h; cases h <;> first | (simp_all [construct]; done) | grind [construct]))

theorem eval_runs : ∀ n,
    (∀ e ρ K, Runs (Step Δ) State.Final n (.ret · K) (.eval e ρ K) (eval Δ n e ρ)) ∧
    (∀ f a K, Runs (Step Δ) State.Final n (.ret · K) (.ret a (.fn f :: K)) (apply Δ n f a)) ∧
    (∀ f vs K, Runs (Step Δ) State.Final n (.ret · K) (.ret f (vs.map .value ++ K)) (applyN Δ n f vs)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ => .zero, fun _ _ _ => .zero, fun _ _ _ => .zero⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨fun e ρ K => ?_, fun f a K => ?_, fun f as K => ?_⟩
    · rw [eval.eq_def]; dsimp only
      split
      · rename_i major ks ms he
        refine .step (.elim he) (.bind (k := (.ret · (.elim ks ms ρ :: K))) (h₁ ..) fun v => ?_)
        match hv : view ks v with
        | none => no_step
        | some (k, vs) =>
        match hi : (ks.map (·.1)).idxOf? k with
        | none => simp only [hi, Run.lift_some, Run.lift_none, Run.ok_bind, Run.stuck_bind]; no_step
        | some i =>
        match hm : ms[i]? with
        | none => simp only [hi, hm, Run.lift_some, Run.lift_none, Run.ok_bind, Run.stuck_bind]; no_step
        | some m =>
        simp only [hi, hm, Run.lift_some, Run.ok_bind]
        exact .trans ⟨1, .head (.iota hv hi hm) .refl⟩ (.bind (h₁ ..) fun f => h₃ ..)
      · rename_i he
        split
        · rename_i i
          match h : ρ.bvars[i]? with
          | none => no_step
          | some v => exact .step (.bvar h) .ret
        · rename_i x
          match h : ρ.fvars x with
          | none => no_step
          | some v => exact .step (.fvar h) .ret
        · exact .step .lit .ret
        · exact .step .lam .ret
        · exact .step .sort .ret
        · exact .step .forallE .ret
        · exact .step .mvar .ret
        · exact .step .mdata (h₁ ..)
        · exact .step .letE (.bind (h₁ ..) fun v => .trans ⟨1, .head .zeta .refl⟩ (h₁ ..))
        · rename_i i s
          refine .step .projE (.bind (h₁ ..) fun v => ?_)
          match h : field i v with
          | none => no_step
          | some v => exact .trans ⟨1, .head (.proj h) .refl⟩ .ret
        · rename_i c us
          match h : Δ.decl c with
          | none => no_step
          | some (.defn b) => exact .step (.delta h) (h₁ ..)
          | some (.ctor p f) =>
            match h' : construct (.ctor p f) c [] with
            | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
            | some v => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.const h h') .ret
          | some (.prim p f) =>
            match h' : construct (.prim p f) c [] with
            | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
            | some v => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.const h h') .ret
        · exact .step (.app he) (.bind (h₁ ..) fun f => .trans ⟨1, .head .arg .refl⟩ (.bind (h₁ ..) fun a => h₂ ..))
    · rw [apply.eq_def]; dsimp only
      split
      · exact .step .erased .ret
      · exact .step .beta (h₁ ..)
      · rename_i c as
        match h : Δ.decl c with
        | none => no_step
        | some d =>
          match h' : construct d c (as ++ [a]) with
          | none => simp only [h', Run.lift_some, Run.lift_none, Run.ok_bind]; no_step
          | some v => simp only [h', Run.lift_some, Run.ok_bind]; exact .step (.pap h h') .ret
      · no_step
    · rw [applyN.eq_def]; dsimp only
      split
      · exact .ret
      · exact .step .arg (.trans ⟨1, .head (.bvar rfl) .refl⟩ <| .bind (h₂ ..) fun g => h₃ ..)

theorem steps_iff : Steps (Step Δ) (.eval e ρ []) (.ret v []) ↔ ∃ n, eval Δ n e ρ = .ok v :=
  Runs.ok_iff (R := Step Δ) (F := State.Final) (k := (State.ret · [])) Step.det State.Final.irred (fun _ => ⟨_, rfl⟩) (fun h => (State.ret.inj h).1) fun n => (eval_runs n).1 e ρ []

theorem safe_iff : Safe (Step Δ) State.Final (.eval e ρ []) ↔ ∀ n, eval Δ n e ρ ≠ .stuck :=
  Runs.safe_iff (R := Step Δ) (F := State.Final) (k := (State.ret · [])) Step.det State.Final.irred (fun _ => ⟨_, rfl⟩) fun n => (eval_runs n).1 e ρ []
end Expr

end OpSem
