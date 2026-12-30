import OpSem.LCNF.Correct
import OpSem.LCNF.Examples
import OpSem.Conv.Examples
import OpSem.Conv.Prims
import OpSem.Conv.Scoped
open Lean Lean.Compiler.LCNF OpSem.Conv OpSem.Conv.Examples OpSem.Examples OpSem.LCNF.Examples

namespace OpSem.LCNF.CorrectExamples

def Δ : Name → Option CDecl
  | `P => some (.ctor 0 2)
  | `fst => some (.defn [] 1 (lam (.proj `P 0 (.bvar 0))))
  | _ => none

/-- The compiled `fst` has one parameter more than the source `fst`. -/
def Γ : Name → Option LDecl
  | `P => some (.ctor 0 2)
  | `fst => some (.code [v 1, v 2] (.let (l 3 (.proj `P 0 (v 1)))
      (.let ⟨v 4, `x, .sort 0, .fvar (v 3) #[.fvar (v 2)]⟩ (.return (v 4)))))
  | _ => none

/-- `(let y := (1, 2).0; (y, y)).0` -/
def shared : Expr :=
  .proj `P 0 (.letE `y ◾ (.proj `P 0 (P (nat 1) (nat 2))) (P (.bvar 0) (.bvar 0)) false)

def code : Code .pure :=
  .let (l 1 (.lit (.nat 1))) <| .let (l 2 (.lit (.nat 2))) <|
  .let (l 3 (.const `P [] #[.fvar (v 1), .fvar (v 2)])) <| .let (l 4 (.proj `P 0 (v 3))) <|
  .let (l 5 (.const `P [] #[.fvar (v 4), .fvar (v 4)])) <| .let (l 6 (.proj `P 0 (v 5))) <|
  .return (v 6)

theorem closed : DClosed Δ where
  defn h us := by
    unfold Δ at h
    split at h <;> cases h
    simp [lam, Model.instantiateLevelParams, Closed]
  prim h := by unfold Δ at h; split at h <;> cases h

theorem conv : DConv Δ Δ R := fun c d h => ⟨d, h, by
  unfold Δ at h
  split at h <;> cases h
  · exact .ctor
  · exact .defn fun _ => .refl _⟩

theorem unfold_fst : Conv Δ Δ R (.app (c `fst) a) (.proj `P 0 a) := by
  have h : ∀ x, Model.instantiate (.proj `P 0 (.bvar 0)) [x] = .proj `P 0 x := by
    simp [Model.instantiate, Model.instantiateAt, Model.liftLooseBVars_zero]
  rw [← h a]
  refine .delta (as := [a]) (as' := [a]) (xs := [(`x, .sort 0, .default)]) (c := `fst) (us := [])
    rfl rfl rfl rfl (b := .proj `P 0 (.bvar 0)) (by simp [Closed]) (.refl _) ?_ fun _ h => .arg h
  intro i a a' h h'; rw [h] at h'; cases h'; exact .refl _

/-- `(fst (1, 2), (1, 2).0).0`. The two components are equal only after `fst` is unfolded. -/
def prog : Expr := .proj `P 0 (P (.app (c `fst) (P (nat 1) (nat 2))) (.proj `P 0 (P (nat 1) (nat 2))))

def unfolded : Expr :=
  .proj `P 0 (P (.proj `P 0 (P (nat 1) (nat 2))) (.proj `P 0 (P (nat 1) (nat 2))))

theorem link (h : ∀ R, Conv Δ Δ R e e') (hc : Closed 0 e) (hc' : Closed 0 e') : Link (Δ, e) (Δ, e') :=
  ⟨⟨closed, hc⟩, ⟨closed, hc'⟩, _, ⟨fun _ _ => trivial, fun _ _ => trivial⟩, trivial, conv, h fun _ => True⟩

theorem prog_shared : Chain (Δ, prog) (Δ, shared) :=
  .step (link (fun _ => .proj (.app (.app .const unfold_fst) (.refl _)))
      (by simp [prog, P, c, nat, Closed]) (by simp [P, nat, Closed])) <|
  .single (link (e := unfolded) (fun _ => .proj (share_pair rfl (.refl _)))
      (by simp [unfolded, P, nat, Closed]) (by simp [shared, P, nat, Closed]))

-- `fun p => (p.0, fst p)` and `fun p => let y := p.0; (y, y)`
example : Chain (Δ, lam (P (.proj `P 0 (.bvar 0)) (.app (c `fst) (.bvar 0))))
    (Δ, lam (.letE `y ◾ (.proj `P 0 (.bvar 0)) (P (.bvar 0) (.bvar 0)) false)) :=
  .step (link (e' := lam (P (.proj `P 0 (.bvar 0)) (.proj `P 0 (.bvar 0))))
      (fun _ => .lam (.app (.refl _) unfold_fst))
      (by simp [lam, P, c, Closed]) (by simp [lam, P, Closed])) <|
  .single (link (fun _ => .lam (share_pair rfl (.refl _)))
      (by simp [lam, P, Closed]) (by simp [lam, P, Closed]))

/-- The expressions that the run of `shared` evaluates. -/
inductive SharedRun : Expr → Prop
  | prog : SharedRun shared
  | body : SharedRun (.letE `y ◾ (.proj `P 0 (P (nat 1) (nat 2))) (P (.bvar 0) (.bvar 0)) false)
  | proj : SharedRun (.proj `P 0 (P (nat 1) (nat 2)))
  | pair : SharedRun (P (nat 1) (nat n))
  | one : SharedRun (.app (c `P) (nat 1))
  | ctor : SharedRun (c `P)
  | nat : SharedRun (nat n)

theorem shared_run (h : SharedRun e) (hs : Sub Δ y e) : SharedRun y := by
  have hp : Δ `P = some (.ctor 0 2) := rfl
  cases h with
  | prog => cases hs; exact .body
  | body => cases hs with
    | letV => exact .proj
    | letB h =>
      cases Eval.det (.proj (eval_P hp .lit .lit) rfl hp rfl rfl) h
      exact .pair
  | proj => cases hs; exact .pair
  | pair => rcases sub_ctor_app hp (eval_one hp .lit) rfl hs with rfl | rfl <;> constructor
  | one => rcases sub_ctor_app hp (eval_ctor hp) rfl hs with rfl | rfl <;> constructor
  | ctor => cases hs with | const hd hr => cases hd; exact (no_red hr).elim
  | nat => cases hs

theorem ΔΓ : ΔRel Δ SharedRun Γ where
  decl h _ hR := by
    generalize he : Expr.const _ _ = e at hR
    cases hR <;> cases he
    cases h
    exact ⟨_, rfl, .ctor⟩
  alts h := by unfold Δ at h; split at h <;> cases h
  nat h := by unfold Δ at h; split at h <;> cases h

theorem P_tr {a b : Expr} (hx : x ∉ L)
    (ha : TrArg Δ R L xs a (.fvar y) k₁ k₀) (hb : TrArg Δ R (y :: L) xs b (.fvar z) k₂ k₁)
    (hk : k₂ = .let ⟨x, `x, .sort 0, .const `P [] #[.fvar y, .fvar z]⟩ k) :
    TrArg Δ R L xs (P a b) (.fvar x) k k₀ := by
  subst hk
  exact .app (h := .const `P []) (as := [.fvar y, .fvar z]) hx
    (.app (as := [.fvar y]) (.app (as := []) (.const rfl .ctor) ha) hb)

theorem shared_tr : TrCode Δ R [] [] shared .ret code :=
  .deliver (x := v 6) (.proj (y := v 5) (n := `x) (t := .sort 0) (by simp)
    (.letE (y := .fvar (v 4)) (.proj (y := v 3) (n := `x) (t := .sort 0) (by simp)
        (P_tr (y := v 1) (z := v 2) (by simp) (.nat (by simp)) (.nat (by simp [v])) rfl))
      (P_tr (y := v 4) (z := v 4) (by simp [LArg.vars, v]) (.bvar rfl) (.bvar rfl) rfl))) .ret

/-- info: "1" -/
#guard_msgs in #eval show? (eval Δ prog)

example (h : Eval Δ prog (nat 1)) : EvalC Γ (fun _ => none) code (.lit (.nat 1)) :=
  Eval.conv_lower_nat h prog_shared shared_run ΔΓ .prog shared_tr

end OpSem.LCNF.CorrectExamples
