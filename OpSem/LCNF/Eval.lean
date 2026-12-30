import OpSem.Syntax.CDecl
import OpSem.Syntax.Model
import Lean.Compiler.LCNF.Basic
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

inductive LVal where
  | erased
  | lit (l : LitValue)
  | const (c : Name) (args : List LVal)
  | clo (σ : FVarId → Option LVal) (ps : List FVarId) (c : Code .pure) (acc : List LVal)

abbrev Env := FVarId → Option LVal

def Env.set (σ : Env) (x : FVarId) (w : LVal) : Env := fun y => if y = x then some w else σ y

def Env.bind (σ : Env) : List FVarId → List LVal → Env
  | x :: xs, w :: ws => Env.bind (Env.set σ x w) xs ws
  | _, _ => σ

def Env.arg (σ : Env) : Lean.Compiler.LCNF.Arg .pure → Option LVal
  | .erased | .type _ => some .erased
  | .fvar x => σ x

inductive LDecl where
  | code (ps : List FVarId) (c : Code .pure)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List LVal → Option LVal)

def LDecl.arity : LDecl → Nat
  | .code ps _ => ps.length
  | .ctor np nf => np + nf
  | .prim n _ => n

def LDecl.valueAt : LDecl → Nat → Bool
  | .ctor np nf, n => decide (n ≤ np + nf)
  | d, n => decide (n < d.arity)

def altFor (k : Name) : List (Alt .pure) → Option (List FVarId × Code .pure)
  | [] => none
  | .alt k' ps c _ :: as => if k = k' then some (ps.toList.map (·.fvarId), c) else altFor k as
  | .default c :: _ => some ([], c)

variable (Γ : Name → Option LDecl)

/-- The alternative that a discriminant selects, with the values of its parameters. -/
inductive Select : LVal → List (Alt .pure) → List FVarId → List LVal → Code .pure → Prop
  | ctor : Γ k = some (.ctor np nf) → altFor k alts = some (ps, c) →
      Select (.const k as) alts ps (as.drop np) c
  | zero : altFor ``Nat.zero alts = some (ps, c) → Select (.lit (.nat 0)) alts ps [] c
  | erased : alts = [.alt k ps c] → Select .erased alts (ps.toList.map (·.fvarId))
      (List.replicate ps.size .erased) c
  | succ : altFor ``Nat.succ alts = some (ps, c) →
      Select (.lit (.nat (n + 1))) alts ps [.lit (.nat n)] c

mutual
inductive EvalC : Env → Code .pure → LVal → Prop
  | let : EvalV σ d.value w → EvalC (Env.set σ d.fvarId w) k r → EvalC σ (.let d k) r
  | fun : EvalC (Env.set σ f (.clo σ (ps.toList.map (·.fvarId)) b [])) k r →
      EvalC σ (.fun (.mk f n ps t b) k) r
  | jp : EvalC (Env.set σ f (.clo σ (ps.toList.map (·.fvarId)) b [])) k r →
      EvalC σ (.jp (.mk f n ps t b) k) r
  | jmp : σ j = some (.clo σ' ps b []) → args.toList.mapM (Env.arg σ) = some ws → ws.length = ps.length →
      EvalC (Env.bind σ' ps ws) b r → EvalC σ (.jmp j args) r
  | cases : σ x = some w → Select Γ w alts.toList ps ws c → EvalC (Env.bind σ ps ws) c r →
      EvalC σ (.cases (.mk T R x alts)) r
  | return : σ x = some w → EvalC σ (.return x) w

inductive EvalV : Env → LetValue .pure → LVal → Prop
  | erased : EvalV σ .erased .erased
  | lit : EvalV σ (.lit l) (.lit l)
  | projErased : σ x = some .erased → EvalV σ (.proj S i x) .erased
  | proj : σ x = some (.const k as) → Γ k = some (.ctor np nf) → as.length = np + nf →
      as[np + i]? = some w → EvalV σ (.proj S i x) w
  | const : args.toList.mapM (Env.arg σ) = some ws → Start c w₀ → ApplyL w₀ ws w →
      EvalV σ (.const c us args) w
  | fvar : σ x = some w₀ → args.toList.mapM (Env.arg σ) = some ws → ApplyL w₀ ws w →
      EvalV σ (.fvar x args) w

inductive Start : Name → LVal → Prop
  | value : Γ c = some d → d.valueAt 0 = true → Start c (.const c [])
  | call : Γ c = some d → CallC d [] w → Start c w

inductive ApplyL : LVal → List LVal → LVal → Prop
  | nil : ApplyL w [] w
  | cons : Apply1 w a w₁ → ApplyL w₁ as r → ApplyL w (a :: as) r

inductive Apply1 : LVal → LVal → LVal → Prop
  | erased : Apply1 .erased a .erased
  | cloValue : acc.length + 1 < ps.length → Apply1 (.clo σ ps c acc) a (.clo σ ps c (acc ++ [a]))
  | cloCall : acc.length + 1 = ps.length → EvalC (Env.bind σ ps (acc ++ [a])) c r →
      Apply1 (.clo σ ps c acc) a r
  | value : Γ c = some d → d.valueAt (as.length + 1) = true →
      Apply1 (.const c as) a (.const c (as ++ [a]))
  | call : Γ c = some d → CallC d (as ++ [a]) r → Apply1 (.const c as) a r

inductive CallC : LDecl → List LVal → LVal → Prop
  | code : ws.length = ps.length → EvalC (Env.bind (fun _ => none) ps ws) c r →
      CallC (.code ps c) ws r
  | prim : ws.length = n → run ws = some r → CallC (.prim n run) ws r
end

end OpSem.LCNF
