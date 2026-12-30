import OpSem.Syntax.Ctx
open Lean

namespace OpSem.CK

inductive State where
  | ev (e : Expr) (K : Ctx)
  | ret (v : Expr) (K : Ctx)

def State.expr : State → Expr
  | .ev e K => Ctx.plug K e
  | .ret v K => Ctx.plug K v

end OpSem.CK
