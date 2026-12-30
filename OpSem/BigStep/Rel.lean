import OpSem.Reduce.Delta
import OpSem.Reduce.Iota
open Lean

namespace OpSem

variable (Δ : Name → Option CDecl)

mutual
inductive Eval : Expr → Expr → Prop
  | erased : Eval erased erased
  | lit : Eval (.lit l) (.lit l)
  | sort : Eval (.sort u) (.sort u)
  | forallE : Eval (.forallE n t b bi) (.forallE n t b bi)
  | lam : Eval (.lam n t b bi) (.lam n t b bi)
  | mdata : Eval e v → Eval (.mdata m e) v
  | letE : Eval e ve → Eval (Model.instantiate1 b ve) v → Eval (.letE n t e b nd) v
  | constErased : Δ c = some .erased → Eval (.const c us) erased
  | constValue : Δ c = some d → d.valueAt 0 = true → Eval (.const c us) (.const c us)
  | const : Δ c = some d → Call d (.const c us) v → Eval (.const c us) v
  | app : Eval f vf → Apply vf a v → Eval (.app f a) v
  | projErased : Eval s erased → Eval (.proj S i s) erased
  | proj : Eval s vs → vs.getAppFn = .const k us → Δ k = some (.ctor np nf) →
      (Model.getAppArgs vs).length = np + nf → (Model.getAppArgs vs)[np + i]? = some v → Eval (.proj S i s) v

inductive Apply : Expr → Expr → Expr → Prop
  | beta : Eval a va → Eval (Model.instantiate1 b va) v → Apply (.lam n t b bi) a v
  | erased : Eval a va → Apply erased a erased
  | value : vf.getAppFn = .const c us → Δ c = some d →
      Arg (d.strictAt (Model.getAppArgs vf).length) a a' →
      d.valueAt ((Model.getAppArgs vf).length + 1) = true → Apply vf a (.app vf a')
  | const : vf.getAppFn = .const c us → Δ c = some d →
      Arg (d.strictAt (Model.getAppArgs vf).length) a a' → Call d (.app vf a') v → Apply vf a v

inductive Arg : Bool → Expr → Expr → Prop
  | strict : Eval a v → Arg true a v
  | lazy : Arg false a a

inductive Call : CDecl → Expr → Expr → Prop
  | delta : Delta d e x → Eval x v → Call d e v
  | iota : Iota d e x → Eval x v → Call d e v
end

end OpSem
