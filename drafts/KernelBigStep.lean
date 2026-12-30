import Lean
open Lean

namespace OpSem

abbrev Consts := Name → Option ConstantInfo

variable (Δ : Consts) (Γ : LocalContext) (HasType : LocalContext → Expr → Expr → Prop)

def IsProof (e : Expr) : Prop := ∃ p, HasType Γ e p ∧ HasType Γ p (.sort .zero)

/-- The proof point `•` at proposition `p`. -/
def dot (p : Expr) : Expr := mkApp (.const ``lcProof []) p

def isCtorApp (v : Expr) : Bool :=
  match v.getAppFn with
  | .const k _ => match Δ k with
    | some (.ctorInfo c) => v.getAppNumArgs == c.numParams + c.numFields
    | _ => false
  | _ => false

def atMajor (v : Expr) : Bool :=
  match v.getAppFn with
  | .const c _ => match Δ c with
    | some (.recInfo r) => v.getAppNumArgs == r.getMajorIdx
    | _ => false
  | _ => false

/-- The levels of `ctor` inside a recursor application `r.{us}`. -/
def ctorLevels (r : RecursorVal) (ctor : ConstructorVal) (us : List Level) : List Level :=
  us.drop (r.levelParams.length - ctor.levelParams.length)

/-- The fields of `ctor` at the levels `us` of the recursor `r` and at parameters `ps`, all
proof points. -/
def dotFields (r : RecursorVal) (us : List Level) (ctor : ConstructorVal) (ps : Array Expr) :
    Array Expr :=
  go ((ConstantInfo.ctorInfo ctor).instantiateTypeLevelParams (ctorLevels r ctor us))
    ps.toList ctor.numFields #[]
where
  go : Expr → List Expr → Nat → Array Expr → Array Expr
    | .forallE _ _ b _, p :: ps, n, fs => go (b.instantiate1 p) ps n fs
    | .forallE _ t b _, [], n + 1, fs => go (b.instantiate1 (dot t)) [] n (fs.push (dot t))
    | _, _, _, fs => fs

mutual
inductive Eval : Expr → Expr → Prop
  | proof : HasType Γ e p → HasType Γ p (.sort .zero) → Eval e (dot p)
  | rel : ¬ IsProof Γ HasType e → EvalR e v → Eval e v

inductive EvalR : Expr → Expr → Prop
  | sort : EvalR (.sort u) (.sort u)
  | forallE : EvalR (.forallE n t b bi) (.forallE n t b bi)
  | lam : EvalR (.lam n t b bi) (.lam n t b bi)
  | lit : EvalR (.lit l) (.lit l)
  | fvar : Γ.find? x = some (.cdecl i x n t bi k) → EvalR (.fvar x) (.fvar x)
  | zeta : Γ.find? x = some (.ldecl i x n t e nd k) → Eval e v → EvalR (.fvar x) v
  | mdata : Eval e v → EvalR (.mdata m e) v
  | letE : Eval (b.instantiate1 e) v → EvalR (.letE n t e b nd) v
  | delta : Δ c = some (.defnInfo d) →
      Eval (d.value.instantiateLevelParams d.levelParams us) v → EvalR (.const c us) v
  | const : Δ c = some ci → ¬ ci.isDefinition → EvalR (.const c us) (.const c us)
  | beta : Eval f (.lam n t b bi) → Eval (b.instantiate1 a) v → EvalR (.app f a) v
  | spine : Eval f vf → ¬ vf.isLambda → atMajor Δ vf = false → EvalR (.app f a) (.app vf a)
  | iota : Eval f vf → vf.getAppFn = .const c us → Δ c = some (.recInfo r) →
      atMajor Δ vf = true → Major r us (vf.getAppArgs.extract 0 r.numParams) a k ps' fs →
      rule ∈ r.rules → rule.ctor = k →
      Eval (mkAppN (rule.rhs.instantiateLevelParams r.levelParams us)
        (vf.getAppArgs.extract 0 (r.numParams + r.numMotives + r.numMinors) ++ fs)) v →
      EvalR (.app f a) v
  | recStuck : Eval f vf → atMajor Δ vf = true → Eval a va → isCtorApp Δ va = false →
      va.getAppFn ≠ .const ``lcProof [] → EvalR (.app f a) (.app vf a)
  | proj : Eval s vs → isCtorApp Δ vs = true → vs.getAppFn = .const k us →
      Δ k = some (.ctorInfo ctor) → vs.getAppArgs[ctor.numParams + i]? = some e →
      Eval e v → EvalR (.proj S i s) v
  | projStuck : Eval s vs → isCtorApp Δ vs = false → EvalR (.proj S i s) (.proj S i vs)

inductive Major :
    RecursorVal → List Level → Array Expr → Expr → Name → Array Expr → Array Expr → Prop
  | ctor : Eval a va → isCtorApp Δ va = true → va.getAppFn = .const k us' →
      Δ k = some (.ctorInfo ctor) →
      Major r us ps a k (va.getAppArgs.extract 0 ctor.numParams)
        (va.getAppArgs.extract ctor.numParams)
  | irr : Eval a (dot p) → r.rules = [rule] → Δ rule.ctor = some (.ctorInfo ctor) →
      HasType Γ (mkAppN (.const rule.ctor (ctorLevels r ctor us))
        (ps ++ dotFields r us ctor ps)) p →
      Major r us ps a rule.ctor ps (dotFields r us ctor ps)
end

end OpSem
