import OpSem.Reduce.Delta
import OpSem.Reduce.Iota
open Lean

namespace OpSem

section Interp
variable (Δ : Name → Option CDecl)

mutual
def eval : Expr → Option Expr
  | .mvar ⟨.anonymous⟩ => some erased
  | .lit l => some (.lit l)
  | .sort u => some (.sort u)
  | .forallE n t b bi => some (.forallE n t b bi)
  | .lam n t b bi => some (.lam n t b bi)
  | .mdata _ e => eval e
  | .letE _ _ e b _ => do eval (Model.instantiate1 b (← eval e))
  | .const c us => do
    match ← Δ c with
    | .erased => some erased
    | d => if d.valueAt 0 then some (.const c us) else call d (.const c us)
  | .app f a => do apply (← eval f) a
  | .proj _ i s => do
    match ← eval s with
    | .mvar ⟨.anonymous⟩ => some erased
    | vs =>
      let .const k _ := vs.getAppFn | none
      let some (.ctor np nf) := Δ k | none
      if (Model.getAppArgs vs).length = np + nf then (Model.getAppArgs vs)[np + i]? else none
  | _ => none
partial_fixpoint

def apply : Expr → Expr → Option Expr
  | .lam _ _ b _, a => do eval (Model.instantiate1 b (← eval a))
  | .mvar ⟨.anonymous⟩, a => do let _ ← eval a; some erased
  | vf, a => do
    let .const c _ := vf.getAppFn | none
    let d ← Δ c
    let a' ← arg (d.strictAt (Model.getAppArgs vf).length) a
    if d.valueAt ((Model.getAppArgs vf).length + 1) then some (.app vf a') else call d (.app vf a')
partial_fixpoint

def arg : Bool → Expr → Option Expr
  | true, a => eval a
  | false, a => some a
partial_fixpoint

def call : CDecl → Expr → Option Expr
  | d@(.cases ..), e => do eval (← iota d e)
  | d, e => do eval (← delta d e)
partial_fixpoint
end

end Interp

end OpSem
