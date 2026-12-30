import Lean
import OpSem.Frontend.Prims
open Lean Meta Elab Term

namespace OpSem

partial def erase (e : Expr) : MetaM Expr := do
  match e with
  | .lit _ | .bvar _ | .mvar _ => return e
  | .sort _ | .forallE .. => return erased
  | _ =>
  let t ← inferType e
  if (← isProp t) || (← isTypeFormerType t) then return erased
  match e with
  | .app f a => return .app (← erase f) (← erase a)
  | .lam n t b bi => withLocalDecl n bi t fun x => do
    return .lam n t ((← erase (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd => withLetDecl n t v fun x => do
    return .letE n t (← erase v) ((← erase (b.instantiate1 x)).abstract #[x]) nd
  | .mdata m b => return .mdata m (← erase b)
  | .proj S i b => return .proj S i (← erase b)
  | e => return e

def casesArity (env : Environment) (c : Name) : Option Nat :=
  if isCasesOnRecursor env c then
    match env.find? c.getPrefix with
    | some (.inductInfo iv) => some (iv.numParams + 1 + iv.numIndices + 1 + iv.ctors.length)
    | _ => none
  else none

def inlineValue (env : Environment) (c : Name) (us : List Level) : Option Expr :=
  if Compiler.hasMacroInlineAttribute env c || isMatcherCore env c then
    (env.find? c).bind fun ci => ci.value?.map fun _ => ci.instantiateValueLevelParams! us
  else none

partial def inlinePass (e : Expr) : MetaM Expr := do
  let env ← getEnv
  if let .const c us := e.getAppFn then
    let as := e.getAppArgs
    if let some v := inlineValue env c us then return ← inlinePass (v.beta as)
    if let some n := casesArity env c then
      if as.size < n then
        return ← inlinePass (← forallBoundedTelescope (← inferType e) (some (n - as.size))
          fun xs _ => do
            let lctx := xs.foldl (fun lctx x => lctx.setUserName x.fvarId! `x) (← getLCtx)
            withLCtx lctx (← getLocalInstances) (mkLambdaFVars xs (mkAppN e xs)))
    return mkAppN (.const c us) (← as.mapM inlinePass)
  match e with
  | .app f a => return .app (← inlinePass f) (← inlinePass a)
  | .lam n t b bi => withLocalDecl n bi t fun x => do
    return .lam n t ((← inlinePass (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd => withLetDecl n t v fun x => do
    return .letE n t (← inlinePass v) ((← inlinePass (b.instantiate1 x)).abstract #[x]) nd
  | .mdata m b => return .mdata m (← inlinePass b)
  | .proj S i b => return .proj S i (← inlinePass b)
  | e => return e

def recursorDecl (rv : RecursorVal) : MetaM (Option CDecl) :=
  forallTelescope rv.type fun xs t => do
    let major := xs[rv.getMajorIdx]!
    let indices := xs[rv.getFirstIndexIdx:rv.getMajorIdx].toArray
    let majorType ← whnf (← inferType major)
    let .const I us := majorType.getAppFn | throwError "unexpected major premise of {rv.name}"
    unless (← getEnv).contains (mkCasesOnName I) do return none
    let params := majorType.getAppArgs.shrink (majorType.getAppNumArgs - rv.numIndices)
    let motive ← mkLambdaFVars (indices.push major) t
    let alts := rv.rules.toArray.map fun r => r.rhs.beta xs[:rv.getFirstIndexIdx].toArray
    let e := mkAppN (.const (mkCasesOnName I) ((← getLevel t) :: us)) (params.push motive ++ indices)
    let v ← mkLambdaFVars xs (mkAppN (.app e major) alts)
    return some (.defn rv.levelParams (Model.lamArity v) v)

/-- The `casesOn` application on `major` that has the type `t` for every index and major premise. -/
def casesOnConst (t major : Expr) (minor : Expr → MetaM Expr) : MetaM Expr := do
  let majorType ← whnf (← inferType major)
  let .const I us := majorType.getAppFn | throwError "{majorType} is not an inductive type"
  let .inductInfo iv ← getConstInfo I | throwError "{I} is not an inductive type"
  let params := majorType.getAppArgs[:iv.numParams].toArray
  let indices := majorType.getAppArgs[iv.numParams:].toArray
  let motive ← forallTelescope (← inferType (mkAppN (.const I us) params)) fun is _ =>
    withLocalDeclD `x (mkAppN (.const I us) (params ++ is)) fun x => mkLambdaFVars (is.push x) t
  let minors ← iv.ctors.toArray.mapM fun k => do
    let k := mkAppN (.const k us) params
    forallTelescope (← inferType k) fun fields _ => do mkLambdaFVars fields (← minor (mkAppN k fields))
  return mkAppN (.const (mkCasesOnName I) ((← getLevel t) :: us))
    (params.push motive ++ indices.push major ++ minors)

/-- The function `fun k => k ◾ … ◾` of type `t`, with one `◾` for each equation that `k` expects. -/
def applyMinor (t : Expr) : MetaM Expr :=
  forallBoundedTelescope t (some 1) fun ks _ => do
    let k := ks[0]!
    let proofs ← forallTelescope (← inferType k) fun eqs _ => eqs.mapM fun h => do
      return mkApp (.const ``lcProof []) (← inferType h)
    mkLambdaFVars ks (mkAppN k proofs)

def noConfusionDecl (ci : ConstantInfo) (info : NoConfusionInfo) : MetaM CDecl :=
  forallBoundedTelescope ci.type (some info.arity) fun xs t => do
    let v ← match info with
      | .perCtor .. => applyMinor t
      | .regular _ lhs rhs =>
        let unreachable := mkApp (.const ``lcUnreachable [← getLevel t]) t
        casesOnConst t xs[lhs]! fun a => casesOnConst t xs[rhs]! fun b => do
          if a.getAppFn == b.getAppFn then
            applyMinor (← whnf (← refine t a b xs[lhs]! xs[rhs]!))
          else return unreachable
    let v ← mkLambdaFVars xs v
    return .defn ci.levelParams (Model.lamArity v) v
where
  refine (t a b lhs rhs : Expr) : MetaM Expr := do
    let mut t := t
    for (x, k) in [(lhs, a), (rhs, b)] do
      let is := (← whnf (← inferType x)).getAppArgs.push x
      let js := (← whnf (← inferType k)).getAppArgs.push k
      for i in is, j in js do
        if i.isFVar then t := t.replaceFVar i j
    return t

/-- The declaration that `toLCNF` compiles for the definition `ci` itself. -/
def ownDecl (ci : ConstantInfo) : MetaM CDecl := do
  let env ← getEnv
  let ci := (env.find? (Compiler.mkUnsafeRecName ci.name)).getD ci
  let some v := ci.value? (allowOpaque := true) | return .erased
  let v := v.replace fun
    | .const n us => (Compiler.isUnsafeRecName? n).map (.const · us)
    | _ => none
  let v ← if env.isProjectionFn ci.name then pure v else
    lambdaTelescope v fun xs b => do mkLambdaFVars xs (← etaExpand b)
  let v ← inlinePass v
  return .defn ci.levelParams (Model.lamArity v) v

def cdeclOf (c : Name) : MetaM (Option CDecl) := do
  if let some d := prims.lookup c then return some d
  let env ← getEnv
  let some ci := env.find? c | return none
  if ← forallTelescope ci.type fun _ t => isProp t then return some .erased
  if c == ``Quot.lcInv then
    return some (.defn ci.levelParams 3
      (← forallTelescope ci.type fun xs _ => mkLambdaFVars xs (.proj ``Quot 0 xs[2]!)))
  if ci matches .axiomInfo _ then return some .neutral
  if ci matches .opaqueInfo _ then
    if ← isTypeFormerType ci.type then return some .neutral
  if let some c' := ((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName) <|>
      (Compiler.getImplementedBy? env c).filter (· != c ++ `_override) then
    let some ci := env.find? c' | return none
    let v ← etaExpand (.const c' (ci.levelParams.map .param))
    return some (.defn ci.levelParams (Model.lamArity v) v)
  if isExtern env c then return none
  if isNoConfusion env c then return some (← noConfusionDecl ci (getNoConfusionInfo env c))
  if isCasesOnRecursor env c then
    let some (.inductInfo iv) := env.find? c.getPrefix | return none
    let alts ← iv.ctors.mapM fun k => do
      let some (.ctorInfo cv) := env.find? k | throwError "{k} is not a constructor"
      return (k, cv.numFields)
    return some (.cases iv.numParams iv.numIndices alts)
  match ci with
  | .ctorInfo cv => return some (.ctor cv.numParams cv.numFields)
  | .recInfo rv => recursorDecl rv
  | .quotInfo { kind := .ctor, .. } => return some (.ctor 2 1)
  | .quotInfo { kind := .lift, .. } =>
    return some (.defn ci.levelParams 6 (← forallTelescope ci.type fun xs _ => do
      mkLambdaFVars xs (mkApp xs[3]! (← mkAppM ``Quot.lcInv #[xs[5]!]))))
  | .defnInfo _ | .opaqueInfo _ => return some (← ownDecl ci)
  | .inductInfo _ | .quotInfo _ => return some .neutral
  | .axiomInfo _ | .thmInfo _ => return some .erased

partial def closure (e : Expr) : MetaM (Std.HashMap Name (CDecl × Expr) × Array Name) :=
  go (e.getUsedConstants.toList ++ primCtors) {} {} #[]
where
  go : List Name → NameSet → Std.HashMap Name (CDecl × Expr) → Array Name →
      MetaM (Std.HashMap Name (CDecl × Expr) × Array Name)
    | [], _, m, missing => return (m, missing)
    | c :: todo, seen, m, missing => do
      if seen.contains c then return ← go todo seen m missing
      let seen := seen.insert c
      match ← cdeclOf c with
      | some d@(.defn _ _ v) =>
        -- `inferType` rejects the projection from `Quot`.
        let b ← if c == ``Quot.lcInv then pure v else erase v
        go (v.getUsedConstants.toList ++ todo) seen (m.insert c (d, b)) missing
      | some d@(.cases _ _ alts) => go (alts.map (·.1) ++ todo) seen (m.insert c (d, erased)) missing
      | some d => go todo seen (m.insert c (d, erased)) missing
      | none => go todo seen m (missing.push c)

end OpSem
