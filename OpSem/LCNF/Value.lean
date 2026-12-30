import OpSem.LCNF.Lower
import OpSem.Contextual.Equiv
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

/-- The closure of `c` receives the arguments `as` that are still missing and then computes what
`w as` computes on `as`. -/
def Delays (Γ : Name → Option LDecl) (σ : Env) (ps : List FVarId) (c : Code .pure) (acc : List LVal)
    (w : List LVal → LVal) : Prop :=
  ∀ as r, acc.length + as.length = ps.length → ApplyL Γ (w as) as r →
    EvalC Γ (Env.bind σ ps (acc ++ as)) c r

mutual
/-- `VRel Δ R Γ v w`: the LCNF value `w` represents the source value `v`. -/
inductive VRel (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : Expr → LVal → Prop
  | erased : VRel Δ R Γ ◾ .erased
  | nat : VRel Δ R Γ (.lit (.natVal m)) (.lit (.nat m))
  | str : VRel Δ R Γ (.lit (.strVal m)) (.lit (.str m))
  | const : Value Δ v → v.getAppFn = .const c us → Δ c = some d → Callable d → R (.const c us) →
      VRels Δ R Γ (Model.getAppArgs v) ws → VRel Δ R Γ v (.const c ws)
  | clo : VEnv Δ R Γ (Env.bind σ ps acc) xs vs → ps.drop acc.length = ps' → ps' ≠ [] →
      ts.length = ps'.length → ps'.Nodup → (∀ x ∈ xs, ∀ y ∈ LArg.vars x, y ∉ ps') →
      (∀ x ∈ xs, ∀ y ∈ LArg.vars x, y ∈ L) → (∀ y ∈ ps', y ∈ L) →
      TrCode Δ R L (ps'.reverse.map .fvar ++ xs) b .ret c →
      VRel Δ R Γ (Model.instantiate (Model.lams ts b) vs) (.clo σ ps c acc)
  | delay : Value Δ v → Funs Δ R (n + 1) v → acc.length + (n + 1) = ps.length →
      (∀ as, as.length = n + 1 → VRel Δ R Γ v (w as)) → Delays Γ σ ps c acc w →
      VRel Δ R Γ v (.clo σ ps c acc)

inductive VRels (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : List Expr → List LVal → Prop
  | nil : VRels Δ R Γ [] []
  | cons : VRel Δ R Γ v w → VRels Δ R Γ vs ws → VRels Δ R Γ (v :: vs) (w :: ws)

inductive VEnv (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) :
    Env → List LArg → List Expr → Prop
  | nil : VEnv Δ R Γ σ [] []
  | cons : Env.arg σ x = some w → VRel Δ R Γ v w → VEnv Δ R Γ σ xs vs →
      VEnv Δ R Γ σ (x :: xs) (v :: vs)
end

/-- Running `J` on the value `w` gives `r`. -/
inductive Resume (Γ : Name → Option LDecl) (σ : Env) : Cont → LVal → LVal → Prop
  | ret : Resume Γ σ .ret w w
  | jmp : σ j = some (.clo σ' [y] b []) → EvalC Γ (Env.set σ' y w) b r → Resume Γ σ (.jmp j) w r
  | app : ys.map σ = as.map some → ApplyL Γ w as r → Resume Γ σ (.app ys) w r

inductive DRel (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : CDecl → LDecl → Prop
  | defn : ps'.length = n → ps'.Nodup →
      (∀ us, ∃ ts b, Model.instantiateLevelParams ps us value = Model.lams ts b ∧ ts.length = n ∧
        TrCode Δ R ps' (ps'.reverse.map .fvar) b .ret c) →
      DRel Δ R Γ (.defn ps n value) (.code ps' c)
  | ctor : DRel Δ R Γ (.ctor np nf) (.ctor np nf)
  | prim : (∀ vs ws v, VRels Δ R Γ vs ws → run vs = some v → R v →
      ∃ w, run' ws = some w ∧ VRel Δ R Γ v w) →
      DRel Δ R Γ (.prim n run) (.prim n run')

/-- `Γ` holds a translation of each declaration of `Δ` that LCNF code can call and that the run evaluates. -/
structure ΔRel (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) : Prop where
  decl : Δ c = some d → Callable d → R (.const c us) → ∃ d', Γ c = some d' ∧ DRel Δ R Γ d d'
  alts : Δ c = some (.cases np ni ks) → (k, nf) ∈ ks → Δ k = some d →
    d.valueAt (np + nf) = true → d = .ctor np nf
  nat : Δ c = some (.cases np ni ks) → ks.map Prod.fst = [``Nat.zero, ``Nat.succ] →
    ks = [(``Nat.zero, 0), (``Nat.succ, 1)]

end OpSem.LCNF
