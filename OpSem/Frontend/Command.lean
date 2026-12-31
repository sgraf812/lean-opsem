import OpSem.Frontend.Program
open Lean Meta Elab Term Command

namespace OpSem

/-- Declares `e` as `c`, together with the functions of its `let rec`s. -/
def addTerm (c : Name) (e : Expr) : TermElabM Expr := do
  let stx ← `(Parser.Command.definition| def $(mkIdent (`_root_ ++ c)) := $(← exprToSyntax e))
  elabMutualDef #[] { header := "" } #[mkDefViewOfDef { isUnsafe := true, computeKind := .noncomputable } stx]
  return (← getConstInfoDefn c).value

/-- `#opsem_eval t` prints the outcome of `t` in the semantics of `Expr`. -/
elab tk:"#opsem_eval " t:term : command => withoutModifyingEnv <| runTermElabM fun _ => do
  let c := `_opsem
  withDeclName c do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if ← logUnassignedUsingErrorInfos (← getMVars e) then throwAbortTerm
    if e.hasSyntheticSorry then throwAbortTerm
    if let some x := (collectFVars {} e).fvarIds[0]? then throwError "cannot evaluate the variable `{Expr.fvar x}`"
    logInfoAt tk ((← run (← addTerm c e)).show (·.show))

end OpSem
