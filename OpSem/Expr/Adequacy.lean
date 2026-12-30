module

public import OpSem.Expr.Step
public import OpSem.Expr.Eval
public import OpSem.Runs
import all Lean.Expr

open Lean Relation

public section

namespace OpSem

namespace Expr
variable {Δ : Decls}

theorem Decls.elimApp?_eq_none {e : Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) : Δ.elimApp? e = none := by
  unfold Decls.elimApp?
  split
  · exact absurd ‹_› (h _ _)
  · rfl

local macro "no_elim" : tactic => `(tactic| exact Decls.elimApp?_eq_none (by intro _ _; simp [Lean.Expr.getAppFn]))

@[grind =] theorem elimApp?_bvar : Δ.elimApp? (.bvar i) = none := by no_elim
@[grind =] theorem elimApp?_fvar : Δ.elimApp? (.fvar x) = none := by no_elim
@[grind =] theorem elimApp?_lit : Δ.elimApp? (.lit l) = none := by no_elim
@[grind =] theorem elimApp?_lam : Δ.elimApp? (.lam x t b bi) = none := by no_elim
@[grind =] theorem elimApp?_sort : Δ.elimApp? (.sort u) = none := by no_elim
@[grind =] theorem elimApp?_forallE : Δ.elimApp? (.forallE x t b bi) = none := by no_elim
@[grind =] theorem elimApp?_mvar : Δ.elimApp? (.mvar m) = none := by no_elim
@[grind =] theorem elimApp?_mdata : Δ.elimApp? (.mdata m e) = none := by no_elim
@[grind =] theorem elimApp?_letE : Δ.elimApp? (.letE x t e b nd) = none := by no_elim
@[grind =] theorem elimApp?_proj : Δ.elimApp? (.proj S i e) = none := by no_elim
@[grind =] theorem elimApp?_const : Δ.elimApp? (.const c us) = none := by
  have : (Expr.const c us).getAppArgs.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList]
    rfl
  simp only [Decls.elimApp?, Lean.Expr.getAppFn, this]
  cases Δ.elim c <;> simp

attribute [grind cases] Step

theorem Step.not_normal (h : Step Δ s t) (h' : Normal (Step Δ) s) : False := h'.not_rel h
theorem Step.runs_silent (h : Step Δ s t) (h' : Runs (Step Δ) final ret n κ t x) :
    Runs (Step Δ) final ret n κ s x := .silent h h'
theorem Step.runs_step (h : Step Δ s t) (h' : Runs (Step Δ) final ret n κ t x) :
    Runs (Step Δ) final ret (n + 1) κ s x := .step h h'
grind_pattern Step.not_normal => Normal (Step Δ) s, Step Δ s t
grind_pattern Step.runs_silent => Runs (Step Δ) final ret n κ s x, Step Δ s t
grind_pattern Step.runs_step => Runs (Step Δ) final ret (n + 1) κ s x, Step Δ s t

grind_pattern Step.bvar => Normal (Step Δ) (State.eval (.bvar i) ρ κ), some v
grind_pattern Step.fvar => Normal (Step Δ) (State.eval (.fvar x) ρ κ), some v
grind_pattern Step.lit => Normal (Step Δ) (State.eval (.lit l) ρ κ)
grind_pattern Step.lam => Normal (Step Δ) (State.eval (.lam x t b bi) ρ κ)
grind_pattern Step.sort => Normal (Step Δ) (State.eval (.sort u) ρ κ)
grind_pattern Step.forallE => Normal (Step Δ) (State.eval (.forallE x t b bi) ρ κ)
grind_pattern Step.mvar => Normal (Step Δ) (State.eval (.mvar m) ρ κ)
grind_pattern Step.mdata => Normal (Step Δ) (State.eval (.mdata m e) ρ κ)
grind_pattern Step.delta => Normal (Step Δ) (State.eval (.const c us) ρ κ), some (Decl.defn b)
grind_pattern Step.const => Normal (Step Δ) (State.eval (.const c us) ρ κ), some d, construct d c [], some v
grind_pattern Step.app => Normal (Step Δ) (State.eval (.app f a) ρ κ)
grind_pattern Step.arg => Normal (Step Δ) (State.ret f (.arg a ρ :: κ))
grind_pattern Step.beta => Normal (Step Δ) (State.ret a (.fn (.clo ρ b) :: κ))
grind_pattern Step.erased => Normal (Step Δ) (State.ret a (.fn .erased :: κ))
grind_pattern Step.pap => Normal (Step Δ) (State.ret a (.fn (.pap c as) :: κ)), some d, construct d c (as ++ [a]), some v
grind_pattern Step.letE => Normal (Step Δ) (State.eval (.letE x t e b nd) ρ κ)
grind_pattern Step.zeta => Normal (Step Δ) (State.ret v (.letE b ρ :: κ))
grind_pattern Step.projE => Normal (Step Δ) (State.eval (.proj S i e) ρ κ)
grind_pattern Step.proj => Normal (Step Δ) (State.ret v (.proj S i :: κ)), some w
grind_pattern Step.elim => Normal (Step Δ) (State.eval e ρ κ), Δ.elimApp? e, some (major, alts)
grind_pattern Step.iota => Normal (Step Δ) (State.ret v (.elim alts ρ :: κ)), some (b, vs)

theorem Step.deterministic : Deterministic (Step Δ) := by
  intro s t u h h'
  grind [construct]

theorem State.normal_of_isFinal {s : State} (h : s.isFinal) : Normal (Step Δ) s := by
  rintro ⟨t, h'⟩
  grind [cases State, cases List]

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
