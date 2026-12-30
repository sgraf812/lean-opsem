import OpSem.Frontend.Program
open Lean Meta Elab Term

namespace OpSem

/-- `#opsem_eval t` evaluates `t` with the semantics of `Expr` and `t` compiled by `toLCNF` with the
semantics of pure LCNF. It prints one outcome if both agree. -/
elab "#opsem_eval " t:term : command => Command.liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let c ← mkAuxDeclName `_opsem
  let s ← withoutModifyingEnv do
    addDecl (.defnDecl (← mkDefinitionValInferringUnsafe c [] (← inferType e) e .abbrev))
    let (v, w) ← runBoth c
    let (v, w) := (v.show (·.show), w.show (·.show))
    return if v = w then v else s!"Expr: {v}\nLCNF: {w}"
  logInfo s

end OpSem
