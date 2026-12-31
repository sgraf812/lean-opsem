import OpSem.Frontend.Program
open Lean Meta Elab Term Command

namespace OpSem

/-- Declares `e` as `c`, together with the functions of its `let rec`s. The messages of the compiler
are dropped, because `runLCNF` reports them. -/
def addTerm (c : Name) (e : Expr) : TermElabM Expr := do
  let log ← Core.getMessageLog
  let stx ← `(Parser.Command.definition| def $(mkIdent (`_root_ ++ c)) := $(← exprToSyntax e))
  try withOptions (Elab.async.set · false) do
    elabMutualDef #[] { header := "" } #[mkDefViewOfDef { isUnsafe := true } stx]
  catch ex => unless (← getEnv).contains c do throw ex
  let v := (← getConstInfoDefn c).value
  Core.setMessageLog log
  return v

/-- `#opsem_eval t` evaluates `t` with the semantics of `Expr` and the code that `toLCNF` generates
for `t` with the semantics of pure LCNF. It prints one outcome if both agree. -/
elab tk:"#opsem_eval " t:term : command => withoutModifyingEnv <| runTermElabM fun _ => do
  let c := `_opsem
  withDeclName c do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if ← logUnassignedUsingErrorInfos (← getMVars e) then throwAbortTerm
    if e.hasSyntheticSorry then throwAbortTerm
    if let some x := (collectFVars {} e).fvarIds[0]? then throwError "cannot evaluate the variable `{Expr.fvar x}`"
    let e ← addTerm c e
    let v := (← run e).show (·.show)
    let w ← try pure m!"{(← runLCNF e).show (·.show)}" catch ex => pure m!"rejected: {ex.toMessageData}"
    logInfoAt tk (if (← w.toString) = v then m!"{v}" else m!"Expr: {v}\nLCNF: {w}")

end OpSem
