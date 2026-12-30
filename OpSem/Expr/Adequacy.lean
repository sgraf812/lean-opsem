module

public import OpSem.Expr.Step
public import OpSem.Expr.Eval
public import OpSem.Runs

open Lean Relation

public section

namespace OpSem

namespace Expr
variable {Δ : Decls}

theorem Step.runs_silent (h : Step Δ s t) (h' : Runs (Step Δ) final ret n κ t x) :
    Runs (Step Δ) final ret n κ s x := .silent h h'
theorem Step.runs_step (h : Step Δ s t) (h' : Runs (Step Δ) final ret n κ t x) :
    Runs (Step Δ) final ret (n + 1) κ s x := .step h h'
grind_pattern Step.runs_silent => Runs (Step Δ) final ret n κ s x, Step Δ s t
grind_pattern Step.runs_step => Runs (Step Δ) final ret (n + 1) κ s x, Step Δ s t

/-- The interpreter with fuel `n` computes the outcomes of the machine. -/
structure Adequate (Δ : Decls) (n : Nat) : Prop where
  eval : ∀ e ρ κ, Runs (Step Δ) State.isFinal .ret n κ (.eval e ρ κ) (eval Δ e ρ n)
  apply : ∀ f a κ, Runs (Step Δ) State.isFinal .ret n κ (.ret a (.fn f :: κ)) (apply Δ f a n)

grind_pattern Adequate.eval => Adequate Δ n, State.eval e ρ κ, Expr.eval Δ e ρ n
grind_pattern Adequate.apply => Adequate Δ n, State.ret a (.fn f :: κ), Expr.apply Δ f a n

theorem adequate : ∀ n, Adequate Δ n
  | 0 => ⟨fun _ _ _ => .zero, fun _ _ _ => .zero⟩
  | n + 1 => by
    have ih := adequate n
    constructor
    · intro e ρ κ
      rw [eval.eq_def]
      cases e <;> grind (gen := 20)
    · intro f a κ
      rw [apply.eq_def]
      grind (gen := 20)

theorem steps_iff : Steps (Step Δ) (.eval e ρ []) (.ret v []) ↔ ∃ n, eval Δ e ρ n = .ok v :=
  Runs.ok_iff Step.deterministic State.normal_of_isFinal (fun _ => rfl)
    (fun h => (State.ret.inj h).1) fun n => (adequate n).eval e ρ []

theorem safe_iff : Safe (Step Δ) State.isFinal (.eval e ρ []) ↔ ∀ n, eval Δ e ρ n ≠ .stuck :=
  Runs.safe_iff (ret := .ret) Step.deterministic State.normal_of_isFinal (fun _ => rfl)
    fun n => (adequate n).eval e ρ []

end Expr

end OpSem
