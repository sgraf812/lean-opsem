import OpSem.Conv.Sim
import OpSem.Relation.Star
open Lean OpSem.Contextual

namespace OpSem.Conv

/-- A closed expression with the declarations of its constants. -/
abbrev Prog := (Name → Option CDecl) × Expr

/-- One conversion step from the program `p` to the program `q`, for a run `R` that contains `p`. -/
structure Link (p q : Prog) : Prop where
  source : DClosed p.1 ∧ Closed 0 p.2
  target : DClosed q.1 ∧ Closed 0 q.2
  conv : ∃ R, Run p.1 R ∧ R p.2 ∧ DConv p.1 q.1 R ∧ Conv p.1 q.1 R p.2 q.2

/-- Finitely many conversion steps, each with its own declarations and its own run. -/
abbrev Chain : Prog → Prog → Prop := Star Link

theorem Link.eval (h : Link p q) (he : Eval p.1 p.2 v) :
    ∃ v', Eval q.1 q.2 v' ∧ Link (p.1, v) (q.1, v') := by
  obtain ⟨⟨hC, hc⟩, ⟨hC', hc'⟩, R, hR, hr, hΔ, h⟩ := h
  obtain ⟨v', he', h⟩ := Eval.conv hR hC hC' hΔ he h hr hc hc'
  exact ⟨v', he', ⟨hC, Eval.closed hC he hc⟩, ⟨hC', Eval.closed hC' he' hc'⟩, R, hR, hR.value hr he, hΔ, h⟩

theorem Chain.eval (h : Chain p q) (he : Eval p.1 p.2 v) :
    ∃ v', Eval q.1 q.2 v' ∧ Chain (p.1, v) (q.1, v') := by
  induction h generalizing v with
  | refl => exact ⟨v, he, .refl⟩
  | step h _ ih =>
    obtain ⟨u, hu, h⟩ := h.eval he
    obtain ⟨v', hv, hs⟩ := ih hu
    exact ⟨v', hv, .step h hs⟩

theorem Chain.eval_lit (h : Chain p q) (he : Eval p.1 p.2 (.lit l)) : Eval q.1 q.2 (.lit l) := by
  induction h with
  | refl => exact he
  | step h _ ih =>
    obtain ⟨⟨hC, hc⟩, ⟨hC', hc'⟩, R, hR, hr, hΔ, h⟩ := h
    exact ih (Eval.conv_lit hR hC hC' hΔ h hr hc hc' he)

end OpSem.Conv
