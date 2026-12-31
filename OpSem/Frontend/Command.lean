import OpSem.Frontend.Program
open Lean Meta Elab Term Command

namespace OpSem

/-- Declares `e` as `c`, together with the functions of its `let rec`s. -/
def addTerm (c : Name) (e : Expr) : TermElabM Expr := do
  let stx ← `(Parser.Command.definition| def $(mkIdent (`_root_ ++ c)) := $(← exprToSyntax e))
  withOptions (warn.classDefReducibility.set · false) do
    elabMutualDef #[] { header := "" } #[mkDefViewOfDef { isUnsafe := true, computeKind := .noncomputable } stx]
  return (← getConstInfoDefn c).value

/-- `#opsem_eval t` prints the outcome of `t` in the semantics of `Expr`. For a stuck term, it lists the
first constants without a model that `t` reaches. -/
elab tk:"#opsem_eval " t:term : command => withoutModifyingEnv <| liftTermElabM do
  let c ← mkAuxDeclName `_opsem
  withDeclName c do
    let e ← withoutErrToSorry do elabTerm t none <* synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if ← logUnassignedUsingErrorInfos (← getMVars e) then throwAbortTerm
    if (← instantiateMVars (← inferType e)).hasExprMVar then throwError "cannot infer the type of{indentExpr e}"
    let e ← addTerm c e
    if ← MonadLog.hasErrors then throwAbortTerm
    let (v, missing) ← run e
    let why := match v, missing.take 3 with
      | .stuck, c :: cs => s!"; the program mentions constants without a model: {", ".intercalate ((c :: cs).map toString)}{if missing.length > 3 then ", …" else ""}"
      | _, _ => ""
    logInfoAt tk (v.show (·.show) ++ why)

end OpSem
