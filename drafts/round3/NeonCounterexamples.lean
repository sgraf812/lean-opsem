import OpSem.BigStep.Rel

open Lean OpSem

namespace Counterexamples

def Δ : Name → Option CDecl
  | `Bool.false => some (.ctor 0 0)
  | `Bool.true  => some (.ctor 0 0)
  | `Bool.casesOn => some (.cases 0 0 [(`Bool.false, 0), (`Bool.true, 0)])
  | `Pair.mk => some (.ctor 0 2)
  | `loop => some (.defn [] 0 (.const `loop []))
  | `g => some (.defn [] 0 (.lit (.natVal 5)))
  | _ => none

-- 1. `loop` diverges (structural recursion on `Eval`).
mutual
theorem loop_div : ∀ {e v}, Eval Δ e v → e = .const `loop [] → False
  | _, _, .const hd hc, he => loop_div_call hc (by cases he; simp [Δ] at hd; exact hd) he
  | _, _, .constValue hd hval, he => by cases he; simp [Δ] at hd; subst hd; simp [CDecl.valueAt, CDecl.arity] at hval
  | _, _, .constErased hd, he => by cases he; simp [Δ] at hd
  | _, _, .erased, he | _, _, .lit, he | _, _, .sort, he | _, _, .forallE, he
  | _, _, .lam, he | _, _, .mdata _, he | _, _, .letE _ _, he
  | _, _, .projErased _, he | _, _, .proj _ _ _ _, he | _, _, .app _ _, he => by cases he
termination_by structural _ _ h _ => h

theorem loop_div_call : ∀ {d e v}, Call Δ d e v → CDecl.defn [] 0 (.const `loop []) = d → e = .const `loop [] → False
  | _, _, _, .delta hdel h', hd, he =>
    loop_div h' (by cases hd; cases he; cases hdel; simp [Model.instantiateLevelParams, Model.getAppArgs, Model.mkAppN])
  | _, _, _, .iota hi _, hd, _ => by cases hd; cases hi
termination_by structural _ _ _ h _ _ => h
end

-- 2. Under-applied `casesOn` η-expansion is FALSE in `OpSem.Eval`!
def eCases : Expr :=
  Model.mkAppN (.const `Bool.casesOn []) [◾, .const `Bool.true [], .const `loop [], .const `Bool.true []]

def eCasesEta : Expr :=
  let f := Expr.lam `m1 ◾ (Expr.lam `m2 ◾
    (Model.mkAppN (.const `Bool.casesOn []) [◾, .const `Bool.true [], .bvar 1, .bvar 0]) .default) .default
  .app (.app f (.const `loop [])) (.const `Bool.true [])

theorem casesOn_evals : Eval Δ eCases (.const `Bool.true []) := by
  have hc : Eval Δ (.const `Bool.casesOn []) (.const `Bool.casesOn []) :=
    .constValue (d := .cases 0 0 [(`Bool.false, 0), (`Bool.true, 0)]) rfl rfl
  have h1 : Eval Δ (.app (.const `Bool.casesOn []) ◾) (.app (.const `Bool.casesOn []) ◾) :=
    .app hc (.value (d := .cases 0 0 [(`Bool.false, 0), (`Bool.true, 0)]) rfl rfl .lazy rfl)
  have h2 : Eval Δ (.app (.app (.const `Bool.casesOn []) ◾) (.const `Bool.true []))
      (.app (.app (.const `Bool.casesOn []) ◾) (.const `Bool.true [])) :=
    .app h1 (.value (d := .cases 0 0 [(`Bool.false, 0), (`Bool.true, 0)]) rfl rfl
      (.strict (.constValue (d := .ctor 0 0) rfl rfl)) rfl)
  have h3 : Eval Δ (.app (.app (.app (.const `Bool.casesOn []) ◾) (.const `Bool.true [])) (.const `loop []))
      (.app (.app (.app (.const `Bool.casesOn []) ◾) (.const `Bool.true [])) (.const `loop [])) :=
    .app h2 (.value (d := .cases 0 0 [(`Bool.false, 0), (`Bool.true, 0)]) rfl rfl .lazy rfl)
  refine .app h3 (.const (d := .cases 0 0 [(`Bool.false, 0), (`Bool.true, 0)]) rfl rfl .lazy
    (.iota (.ctor (vm := .const `Bool.true []) (k := `Bool.true) (us' := []) (j := 1) (nf := 0) (minor := .const `Bool.true [])
      (by simp [Model.getAppArgs]) (by simp [Model.getAppArgs]) rfl rfl rfl
      (by simp [Model.getAppArgs]) (by simp [Model.getAppArgs])) ?_))
  simpa [Model.getAppArgs, Model.mkAppN] using Eval.constValue (Δ := Δ) (c := `Bool.true) (us := []) (d := .ctor 0 0) rfl rfl

theorem casesOn_eta_diverges : ∀ v, ¬ Eval Δ eCasesEta v := by
  intro v h
  cases h with
  | app hf _ =>
    cases hf with
    | app hf1 ha1 =>
      cases hf1
      cases ha1 with
      | beta ha_loop _ => exact loop_div ha_loop rfl
      | value hfn | const hfn => simp [Expr.getAppFn] at hfn

-- 3. Ctor η-expansion fails on unmodified `Eval.proj` (which lacks saturation check)!
def eCtorProj : Expr :=
  .proj `Pair 0 (.app (.const `Pair.mk []) (.lit (.natVal 5)))

def eCtorEtaProj : Expr :=
  let etaPair := Expr.lam `x ◾ (Expr.lam `y ◾ (.app (.app (.const `Pair.mk []) (.bvar 1)) (.bvar 0)) .default) .default
  .proj `Pair 0 (.app etaPair (.lit (.natVal 5)))

theorem ctor_proj_evals : Eval Δ eCtorProj (.lit (.natVal 5)) := by
  refine .proj (vs := .app (.const `Pair.mk []) (.lit (.natVal 5))) (k := `Pair.mk) (us := []) (np := 0) (nf := 2) ?_ rfl rfl (by simp [Model.getAppArgs])
  exact .app (.constValue (d := .ctor 0 2) rfl rfl)
    (.value (d := .ctor 0 2) rfl rfl (.strict .lit) rfl)

theorem ctor_eta_proj_stuck : ∀ v, ¬ Eval Δ eCtorEtaProj v := by
  intro v h
  cases h with
  | projErased hs =>
    cases hs with
    | app hf ha =>
      cases hf
      cases ha with
      | beta ha1 hb => cases ha1; simp [Model.instantiate1] at hb; cases hb
      | const hfn => simp [Expr.getAppFn] at hfn
  | proj hs hfn _ _ =>
    cases hs with
    | app hf ha =>
      cases hf
      cases ha with
      | beta ha1 hb =>
        cases ha1; simp [Model.instantiate1] at hb
        cases hb; simp [Expr.getAppFn] at hfn
      | value hfn' | const hfn' => simp [Expr.getAppFn] at hfn'

-- 4. O1 value-equality failure on `(g, fun z => g)` vs `let y := g; (y, fun z => y)`:
def eShare : Expr :=
  .app (.app (.const `Pair.mk []) (.const `g [])) (.lam `z ◾ (.const `g []) .default)

def eShareZeta : Expr :=
  .letE `y ◾ (.const `g []) (.app (.app (.const `Pair.mk []) (.bvar 0)) (.lam `z ◾ (.bvar 1) .default)) false

theorem eval_g : Eval Δ (.const `g []) (.lit (.natVal 5)) :=
  .const (d := .defn [] 0 (.lit (.natVal 5))) rfl (.delta (.defn rfl) .lit)

theorem share_evals :
    Eval Δ eShare (.app (.app (.const `Pair.mk []) (.lit (.natVal 5))) (.lam `z ◾ (.const `g []) .default)) := by
  have h1 : Eval Δ (.app (.const `Pair.mk []) (.const `g [])) (.app (.const `Pair.mk []) (.lit (.natVal 5))) :=
    .app (.constValue (d := .ctor 0 2) rfl rfl) (.value (d := .ctor 0 2) rfl rfl (.strict eval_g) rfl)
  exact .app h1 (.value (d := .ctor 0 2) rfl rfl (.strict .lam) rfl)

theorem shareZeta_evals :
    Eval Δ eShareZeta (.app (.app (.const `Pair.mk []) (.lit (.natVal 5))) (.lam `z ◾ (.lit (.natVal 5)) .default)) := by
  refine .letE eval_g ?_
  have h1 : Eval Δ (.app (.const `Pair.mk []) (.lit (.natVal 5))) (.app (.const `Pair.mk []) (.lit (.natVal 5))) :=
    .app (.constValue (d := .ctor 0 2) rfl rfl) (.value (d := .ctor 0 2) rfl rfl (.strict .lit) rfl)
  exact .app h1 (.value (d := .ctor 0 2) rfl rfl (.strict .lam) rfl)

theorem share_values_ne :
    Expr.app (.app (.const `Pair.mk []) (.lit (.natVal 5))) (.lam `z ◾ (.const `g []) .default) ≠
    Expr.app (.app (.const `Pair.mk []) (.lit (.natVal 5))) (.lam `z ◾ (.lit (.natVal 5)) .default) := by
  intro h; cases h

#print axioms casesOn_evals
#print axioms casesOn_eta_diverges
#print axioms ctor_proj_evals
#print axioms ctor_eta_proj_stuck
#print axioms share_evals
#print axioms shareZeta_evals
#print axioms share_values_ne

end Counterexamples
