module

public import OpSem.LCNF.Pure.Step
public import OpSem.LCNF.Pure.Eval
public import OpSem.Runs

open Lean Lean.Compiler.LCNF Relation

public section

namespace OpSem

namespace LCNF.Pure
variable {Γ : Decls}

theorem Step.runs_silent (h : Step Γ s t) (h' : Runs (Step Γ) final ret n κ t x) :
    Runs (Step Γ) final ret n κ s x := .silent h h'
theorem Step.runs_step (h : Step Γ s t) (h' : Runs (Step Γ) final ret n κ t x) :
    Runs (Step Γ) final ret (n + 1) κ s x := .step h h'
grind_pattern Step.runs_silent => Runs (Step Γ) final ret n κ s x, Step Γ s t
grind_pattern Step.runs_step => Runs (Step Γ) final ret (n + 1) κ s x, Step Γ s t

/-- The interpreter with fuel `n` computes the outcomes of the machine. -/
structure Adequate (Γ : Decls) (n : Nat) : Prop where
  eval : ∀ c σ κ, Runs (Step Γ) State.isFinal .ret n κ (.eval c σ κ) (eval Γ c σ n)
  evalLet : ∀ e σ κ, Runs (Step Γ) State.isFinal .ret n κ (.evalLet e σ κ) (evalLet Γ e σ n)
  const : ∀ c κ, Runs (Step Γ) State.isFinal .ret n κ (.const c κ) (const Γ c n)
  apply : ∀ f a κ, Runs (Step Γ) State.isFinal .ret n κ (.ret a (.fn f :: κ)) (apply Γ f a n)
  applyN : ∀ f as κ, Runs (Step Γ) State.isFinal .ret n κ (.ret f (as.map .arg ++ κ)) (applyN Γ f as n)

grind_pattern Adequate.eval => Adequate Γ n, State.eval c σ κ, Pure.eval Γ c σ n
grind_pattern Adequate.evalLet => Adequate Γ n, State.evalLet e σ κ, Pure.evalLet Γ e σ n
grind_pattern Adequate.const => Adequate Γ n, State.const c κ, Pure.const Γ c n
grind_pattern Adequate.apply => Adequate Γ n, State.ret a (.fn f :: κ), Pure.apply Γ f a n
grind_pattern Adequate.applyN => Adequate Γ n, State.ret f (as.map .arg ++ κ), Pure.applyN Γ f as n

theorem adequate : ∀ n, Adequate Γ n
  | 0 => ⟨fun _ _ _ => .zero, fun _ _ _ => .zero, fun _ _ => .zero, fun _ _ _ => .zero, fun _ _ _ => .zero⟩
  | n + 1 => by
    have ih := adequate n
    constructor
    · intro c σ κ
      rw [eval.eq_def]
      cases c <;> grind (gen := 20)
    · intro e σ κ
      rw [evalLet.eq_def]
      cases e <;> grind (gen := 20)
    · intro c κ
      rw [const.eq_def]
      grind (gen := 20)
    · intro f a κ
      rw [apply.eq_def]
      grind (gen := 20)
    · intro f as κ
      rw [applyN.eq_def]
      cases as <;> grind (gen := 20)

theorem steps_iff : Steps (Step Γ) (.init c) (.ret v []) ↔ ∃ n, const Γ c n = .ok v :=
  Runs.ok_iff Step.deterministic State.normal_of_isFinal (fun _ => rfl)
    (fun h => (State.ret.inj h).1) fun n => (adequate n).const c []

theorem safe_iff : Safe (Step Γ) State.isFinal (.init c) ↔ ∀ n, const Γ c n ≠ .stuck :=
  Runs.safe_iff (ret := .ret) Step.deterministic State.normal_of_isFinal (fun _ => rfl)
    fun n => (adequate n).const c []

end LCNF.Pure

end OpSem
