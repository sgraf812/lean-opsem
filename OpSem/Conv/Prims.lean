import OpSem.Conv.Sim
import OpSem.Frontend.Prims
open Lean

namespace OpSem.Conv

variable {Δ Δ' : Name → Option CDecl} {R : Expr → Prop}

theorem Conv.refl : ∀ e, Conv Δ Δ' R e e
  | .bvar _ => .bvar
  | .fvar _ => .fvar
  | .mvar _ => .mvar
  | .sort _ => .sort
  | .const .. => .const
  | .app f a => .app (Conv.refl f) (Conv.refl a)
  | .lam _ _ b _ => .lam (Conv.refl b)
  | .forallE .. => .forallE
  | .letE _ _ v b _ => .letE (Conv.refl v) (Conv.refl b)
  | .lit _ => .lit
  | .mdata _ e => .mdata (Conv.refl e)
  | .proj _ _ e => .proj (Conv.refl e)

theorem mapM_litOf?_conv (hs : Convs Δ Δ' R as as') (hv : ∀ a ∈ as', Value Δ' a)
    (h : as.mapM litOf? = some ls) : as'.mapM litOf? = some ls := by
  induction as generalizing as' ls with
  | nil => cases hs; exact h
  | cons a as ih =>
    cases hs with
    | cons ha hs =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h ⊢
      obtain ⟨l, hl, ls, hls, rfl⟩ := h
      cases a <;> simp [litOf?] at hl
      subst hl
      cases ha.lit_inv (hv _ (by simp)) rfl
      exact ⟨_, rfl, ls, ih hs (fun a ha => hv a (by simp [ha])) hls, rfl⟩

theorem DRel.litOp : DRel Δ Δ' R (.prim n (litOp f)) (.prim n (litOp f)) := .prim fun as as' x hs hv h => by
  simp only [OpSem.litOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ls, h₁, h₂⟩ := h
  exact ⟨x, ⟨ls, mapM_litOf?_conv hs hv h₁, h₂⟩, .refl x⟩

theorem DRel.prims : ∀ p ∈ prims, DRel Δ Δ' R p.2 p.2 := by
  have : DRel Δ Δ' R (.prim 0 fun _ => none) (.prim 0 fun _ => none) := .prim fun _ _ _ _ _ h => nomatch h
  simp [OpSem.prims, natOp, DRel.litOp, this]

theorem prims_closed : ∀ p ∈ prims, ∀ n run, p.2 = .prim n run → ∀ as x, run as = some x →
    Closed 0 x := by
  simp only [prims, List.forall_mem_cons, CDecl.prim.injEq, and_imp, natOp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;>
    (rintro n run rfl rfl as x h)
  · cases h
  all_goals
    simp only [litOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ls, _, h⟩ := h
    (try split at h) <;> cases h <;> simp [mkNat, mkBool, mkDec, mkAppN, Closed]

end OpSem.Conv
