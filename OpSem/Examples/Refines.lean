import OpSem.ToLCNF.Refines
open Lean Lean.Compiler.LCNF Relation

namespace OpSem

namespace Examples

/-- `fun x => x` -/
def idExpr : Expr.Val := .clo {} (.bvar 0)

/-- `fun x := return x` -/
def idLCNF : LCNF.Pure.Val := .clo (fun _ => none) ⟨[⟨`x⟩], .return ⟨`x⟩⟩

/-- `fun x := let y := 5; return y` -/
def fiveLCNF : LCNF.Pure.Val :=
  .clo (fun _ => none) ⟨[⟨`x⟩], .let ⟨⟨`y⟩, `y, .sort 0, .lit (.nat 5)⟩ (.return ⟨`y⟩)⟩

theorem idExpr_steps : RelatesInSteps (Expr.Step Δ) (.ret a [.fn idExpr]) (.ret a []) 2 :=
  .head .beta (.head (.bvar rfl) (.refl _))

theorem idLCNF_steps : RelatesInSteps (LCNF.Pure.Step Γ) (.ret b [.fn idLCNF]) (.ret b []) 2 :=
  .head (.beta rfl) (.head (.return (by simp [LCNF.Pure.Env.set])) (.refl _))

theorem fiveLCNF_steps :
    RelatesInSteps (LCNF.Pure.Step Γ) (.ret b [.fn fiveLCNF]) (.ret (.lit (.nat 5)) []) 5 :=
  .head (.beta rfl) (.head .letE (.head .lit (.head .zeta (.head (.return (by simp [LCNF.Pure.Env.set])) (.refl _)))))

example : ToLCNF.Agree Δ Γ n idExpr idLCNF := by
  rw [ToLCNF.Agree]
  refine .fn rfl rfl fun m _ a b hab k _ v hv => ⟨b, ⟨2, idLCNF_steps⟩, ?_⟩
  cases hv.eq_normal Expr.Step.deterministic idExpr_steps (Expr.State.normal_of_isFinal rfl) (Expr.State.normal_of_isFinal rfl)
  exact hab.mono (Nat.sub_le _ _)

example : ¬ ToLCNF.Agree Δ Γ 3 idExpr fiveLCNF := by
  intro h
  rw [ToLCNF.Agree] at h
  cases h with | fn _ _ h =>
  obtain ⟨w, ⟨_, hw⟩, h⟩ := h 2 (by decide) (.lit (.natVal 3)) (.lit (.nat 3)) (by rw [ToLCNF.Agree]; exact .lit) 2
    (Nat.le_refl _) _ idExpr_steps
  cases hw.eq_normal LCNF.Pure.Step.deterministic fiveLCNF_steps (LCNF.Pure.State.normal_of_isFinal rfl)
    (LCNF.Pure.State.normal_of_isFinal rfl)
  rw [ToLCNF.Agree] at h
  cases h with | fn h => cases h

end Examples

end OpSem
