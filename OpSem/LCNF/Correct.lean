import OpSem.LCNF.Sim
import OpSem.Conv.Chain
open Lean Lean.Compiler.LCNF OpSem.Conv

namespace OpSem.LCNF

variable {Δ Δ' : Name → Option CDecl} {Γ : Name → Option LDecl} {R : Expr → Prop}

theorem Eval.conv_lower (h : Eval Δ e v) (hc : Chain (Δ, e) (Δ', e'))
    (hS : ∀ {y e}, R e → Sub Δ' y e → R y) (hΓ : ΔRel Δ' R Γ) (hR : R e')
    (ht : TrCode Δ' R [] [] e' .ret c) :
    ∃ v' w, EvalC Γ (fun _ => none) c w ∧ Chain (Δ, v) (Δ', v') ∧ VRel Δ' R Γ v' w := by
  obtain ⟨v', h', hv⟩ := hc.eval h
  obtain ⟨w, hw, hr⟩ := Eval.lower hS hΓ hR h' ht
  exact ⟨v', w, hw, hv, hr⟩

theorem Eval.conv_lower_nat (h : Eval Δ e (.lit (.natVal n))) (hc : Chain (Δ, e) (Δ', e'))
    (hS : ∀ {y e}, R e → Sub Δ' y e → R y) (hΓ : ΔRel Δ' R Γ) (hR : R e')
    (ht : TrCode Δ' R [] [] e' .ret c) : EvalC Γ (fun _ => none) c (.lit (.nat n)) :=
  Eval.lower_nat hS hΓ hR (hc.eval_lit h) ht

end OpSem.LCNF
