import Lean
import OpSem.Frontend.Compile
import OpSem.BigStep.Interp
open Lean Meta Elab Term

namespace OpSem

def showValue (v : Expr) : Expr :=
  v.replace fun
    | .mvar ⟨.anonymous⟩ => some (.const (Name.mkSimple "◾") [])
    | _ => none

elab "#opsem_eval " t:term : command => Command.liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← inlinePass (← instantiateMVars e)
  let (m, missing) ← closure e
  let bad := m.toList.filterMap fun (c, d, b) => if d.check b then none else some c
  unless bad.isEmpty do throwError "erase fails the Er check for {bad}"
  match eval (fun c => m[c]?.map fun p => p.1.withBody p.2) e with
  | some v' =>
    match eval (fun c => m[c]?.map (·.1)) e with
    | some v =>
      unless erCheck v v' do
        throwError "source value {showValue v} is not related to target value {showValue v'}"
    | none => throwError "source side stuck; target value {showValue v'}"
    logInfo ((toString (← ppExpr (showValue v'))).replace "«◾»" "◾")
  | none =>
    if missing.isEmpty then logInfo "stuck" else logInfo m!"stuck; no declaration for {missing}"

end OpSem
