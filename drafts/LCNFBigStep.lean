import Lean
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

abbrev PCode := Code .pure

inductive LVal where
  | erased
  | lit (v : LitValue)
  | ctor (c : Name) (args : Array LVal)
  | clo (ρ : FVarId → Option LVal) (ps : Array (Param .pure)) (b : PCode) (acc : Array LVal)
  | pap (c : Name) (acc : Array LVal)

abbrev Env := FVarId → Option LVal

def Env.set (ρ : Env) (x : FVarId) (v : LVal) : Env := fun y => if y == x then some v else ρ y

def Env.bind (ρ : Env) (ps : Array (Param .pure)) (vs : Array LVal) : Env :=
  (ps.zip vs).foldl (fun ρ (p, v) => Env.set ρ p.fvarId v) ρ

def Env.arg (ρ : Env) : Arg .pure → Option LVal
  | .erased | .type _ => some .erased
  | .fvar x => ρ x

/-- The compiled declarations `Γ` and the kernel constants `Δ`, for constructor layouts. -/
structure Prog where
  Γ : Name → Option (Decl .pure)
  Δ : Name → Option ConstantInfo

def Prog.arity (P : Prog) (c : Name) : Option Nat :=
  match P.Γ c, P.Δ c with
  | some d, _ => some d.params.size
  | none, some (.ctorInfo k) => some (k.numParams + k.numFields)
  | _, _ => none

def Prog.numParams (P : Prog) (k : Name) : Nat :=
  match P.Δ k with
  | some (.ctorInfo k) => k.numParams
  | _ => 0

variable (P : Prog) (Prim : Name → Array LVal → LVal → Prop)

def altFor (k : Name) : List (Alt .pure) → Option (Array (Param .pure) × PCode ⊕ PCode)
  | [] => none
  | .alt k' ps c _ :: as => if k == k' then some (.inl (ps, c)) else altFor k as
  | .default c :: _ => some (.inr c)
  | _ :: as => altFor k as

mutual
inductive EvalC : Env → PCode → LVal → Prop
  | let : EvalV ρ d.value w → EvalC (Env.set ρ d.fvarId w) k r → EvalC ρ (.let d k) r
  | fun : EvalC (Env.set ρ f (.clo ρ ps b #[])) k r → EvalC ρ (.fun (.mk f n ps t b) k) r
  | jp : EvalC (Env.set ρ f (.clo ρ ps b #[])) k r → EvalC ρ (.jp (.mk f n ps t b) k) r
  | jmp : ρ j = some (.clo ρ' ps b #[]) → args.mapM (Env.arg ρ) = some vs →
      EvalC (Env.bind ρ' ps vs) b r → EvalC ρ (.jmp j args) r
  | cases : ρ x = some (.ctor k as) → altFor k alts.toList = some (.inl (ps, c)) →
      EvalC (Env.bind ρ ps (as.extract (P.numParams k))) c r →
      EvalC ρ (.cases (.mk T R x alts)) r
  | casesDefault : ρ x = some (.ctor k as) → altFor k alts.toList = some (.inr c) →
      EvalC ρ c r → EvalC ρ (.cases (.mk T R x alts)) r
  | ret : ρ x = some v → EvalC ρ (.return x) v

inductive EvalV : Env → LetValue .pure → LVal → Prop
  | lit : EvalV ρ (.lit l) (.lit l)
  | erased : EvalV ρ .erased .erased
  | proj : ρ s = some (.ctor k as) → as[P.numParams k + i]? = some v →
      EvalV ρ (.proj T i s) v
  | const : args.mapM (Env.arg ρ) = some vs → Start c v₀ → ApplyL v₀ vs.toList v →
      EvalV ρ (.const c us args) v
  | fvar : ρ f = some vf → args.mapM (Env.arg ρ) = some vs → ApplyL vf vs.toList v →
      EvalV ρ (.fvar f args) v

inductive Start : Name → LVal → Prop
  | fire : P.arity c = some 0 → Fire c #[] v → Start c v
  | pap : P.arity c = some (n + 1) → Start c (.pap c #[])

inductive ApplyL : LVal → List LVal → LVal → Prop
  | nil : ApplyL v [] v
  | cons : Apply1 f a g → ApplyL g as v → ApplyL f (a :: as) v

inductive Apply1 : LVal → LVal → LVal → Prop
  | erased : Apply1 .erased a .erased
  | cloAcc : acc.size + 1 < ps.size → Apply1 (.clo ρ ps b acc) a (.clo ρ ps b (acc.push a))
  | cloFire : acc.size + 1 = ps.size → EvalC (Env.bind ρ ps (acc.push a)) b v →
      Apply1 (.clo ρ ps b acc) a v
  | papAcc : P.arity c = some n → acc.size + 1 < n → Apply1 (.pap c acc) a (.pap c (acc.push a))
  | papFire : P.arity c = some n → acc.size + 1 = n → Fire c (acc.push a) v →
      Apply1 (.pap c acc) a v

inductive Fire : Name → Array LVal → LVal → Prop
  | code : P.Γ c = some d → d.value = .code b → EvalC (Env.bind (fun _ => none) d.params vs) b v →
      Fire c vs v
  | extern : P.Γ c = some d → d.value = .extern e → Prim c vs v → Fire c vs v
  | ctor : P.Γ c = none → P.Δ c = some (.ctorInfo k) → Fire c vs (.ctor c vs)
end

end OpSem.LCNF
