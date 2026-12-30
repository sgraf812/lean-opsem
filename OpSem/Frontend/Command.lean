import OpSem.Frontend.Program
open Lean Meta Elab Term

namespace OpSem

/-- `#opsem_eval t` prints the outcome of `t` in the semantics of `Expr`. -/
elab "#opsem_eval " t:term : command => Command.liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let c ← mkAuxDeclName `_opsem
  let s ← withoutModifyingEnv do
    addDecl (.defnDecl (← mkDefinitionValInferringUnsafe c [] (← inferType e) e .abbrev))
    return (← run c).show (·.show)
  logInfo s

end OpSem
