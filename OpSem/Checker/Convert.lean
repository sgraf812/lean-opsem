import OpSem.Checker.Readback
import OpSem.Frontend.Compile
open Lean Meta Lean.Compiler.LCNF

/-! A search for a conversion between an erased source expression and the readback of its LCNF code.

The target binds each result with a `let`. The search compares the source with the target after it
unfolds these `let`s, and it records each `let` whose value the source evaluates in the same scope. A
`let` without such a record must bind a value. -/

namespace OpSem.Checker

structure Ctx where
  scope : Nat := 0
  /-- The current source position is evaluated in each run of the current scope. -/
  strict : Bool := true

structure St where
  nextScope : Nat := 1
  /-- The scope and the value of each target `let`. -/
  defs : Std.HashMap FVarId (Nat × Expr) := {}
  /-- The values of `defs` with an unfolded head, and the `let`s that this unfolding uses. -/
  heads : Std.HashMap FVarId (Expr × Array FVarId) := {}
  trail : Array FVarId := #[]
  /-- Variables that stand for the arguments of an η-expanded target function. -/
  etaVars : FVarIdSet := {}
  lets : Std.HashMap Nat (Array FVarId) := {}
  marked : FVarIdSet := {}
  extras : Std.HashMap Nat (Array Expr) := {}
  memo : Std.HashSet (Expr × Expr × Nat × Bool) := {}
  rules : NameSet := {}
  steps : Nat := 0
  decls : Std.HashMap Name (Option CDecl) := {}

abbrev CM := ReaderT Ctx <| StateRefT St MetaM

def note (r : Name) : CM Unit := modify fun s => { s with rules := s.rules.insert r }

def declOf (c : Name) : CM (Option CDecl) := do
  if let some d := (← get).decls[c]? then return d
  let d ← match ← cdeclOf c with
    | some (.defn ps n v) => pure (some (.defn ps n (← if c == ``Quot.lcInv then pure v else erase v)))
    | d => pure d
  modify fun s => { s with decls := s.decls.insert c d }
  return d

/-- The rule by which `toLCNF` unfolds the constant `c`. -/
def unfoldRule (c : Name) : CM (Option Name) := do
  let env ← getEnv
  if let some info := env.getProjectionFnInfo? c then
    return if isRuntimeBuiltinType info.ctorName.getPrefix then none else some `projFn
  if c == ``Quot.lift then return some `quotLift
  if isCasesOnRecursor env c then return none
  if isNoConfusion env c then return some `noConfusion
  if ((Compiler.CSimp.ext.getState env).map.find? c).isSome then return some `csimp
  if Compiler.hasMacroInlineAttribute env c || isMatcherCore env c then return some `inline
  if ← isMatcherLike c then return some `inline
  if isCasesOnLike env c then return some `sparseCases
  if (env.find? c) matches some (.recInfo _) then return some `recursor
  if [``Eq.recOn, ``Eq.ndrec, ``HEq.ndrec].contains c then return some `recursor
  return none

def evaluated (e : Expr) : CM Unit := do
  if (← read).strict then
    let i := (← read).scope
    modify fun s => { s with extras := s.extras.insert i ((s.extras.getD i #[]).push e) }

def fresh : CM FVarId := return ⟨← mkFreshId⟩

/-- Binds the outer `let`s of `t` to new variables of scope `i`. -/
partial def openLets (i : Nat) (t : Expr) : CM Expr := do
  match t with
  | .letE _ _ v b _ =>
    let v ← openLets i v
    let y ← fresh
    modify fun s => { s with
      defs := s.defs.insert y (i, v), lets := s.lets.insert i ((s.lets.getD i #[]).push y) }
    openLets i (b.instantiate1 (.fvar y))
  | t => return t

/-- The number of leading arguments and the fields of the constructors, if `c` is a `casesOn`. -/
def cases? (c : Name) : CM (Option (Nat × List (Name × Nat))) := do
  unless isCasesOnRecursor (← getEnv) c do return none
  match ← declOf c with
  | some (.cases np ni ks) => return some (np + 1 + ni, ks)
  | _ => return none

/-- `fun xs => m xs as`, where `xs` are the `nf` fields of an alternative. -/
def pushArgs (m : Expr) (nf : Nat) (as : Array Expr) : Expr :=
  let b := (m.liftLooseBVars 0 nf).beta ((Array.range nf).reverse.map .bvar)
  let b := b.beta (as.map (·.liftLooseBVars 0 nf))
  nf.fold (init := b) fun _ _ b => .lam `x ◾ b .default

/-- Moves the arguments after the last alternative into the alternatives. -/
def pushCaseArgs (e : Expr) : CM Expr := do
  let .const c _ := e.getAppFn | return e
  let some (k, ks) ← cases? c | return e
  let as := e.getAppArgs
  let n := k + 1 + ks.length
  if as.size ≤ n then return e
  note `caseArgs
  let extra := as[n:].toArray
  let ms := (Array.range ks.length).map fun i => pushArgs as[k + 1 + i]! ks[i]!.2 extra
  return mkAppN e.getAppFn (as[:k + 1].toArray ++ ms)

/-- Reduces the head of the source expression `e`. -/
partial def normSrc (e : Expr) : CM Expr := do
  match e with
  | .mdata _ e => normSrc e
  | .letE _ _ v b _ => note `zeta; evaluated v; normSrc (b.instantiate1 v)
  | .app .. | .const .. =>
    let as := e.getAppArgs
    match e.getAppFn with
    | .mdata _ f => normSrc (mkAppN f as)
    | .lam _ _ b _ =>
      note `beta; evaluated as[0]!
      normSrc (mkAppN (b.instantiate1 as[0]!) as[1:])
    | .letE _ _ v b _ => note `zeta; evaluated v; normSrc (mkAppN (b.instantiate1 v) as)
    | .const c _ =>
      if let some r ← unfoldRule c then
        if let some (.defn _ _ v) ← declOf c then
          note r
          if as.isEmpty then return v
          return ← normSrc (mkAppN v as)
      if let some (k, ks) ← cases? c then
        if as.size > k then
          if let [(_, nf)] := ks then
            if isErased (← normSrcLazy as[k]!) then
              note `casesErased
              return ← normSrc (mkAppN as[k + 1]! (.replicate nf ◾ ++ as[k + 2:]))
        for x in as[k + 1 + ks.length:] do evaluated x
        return ← pushCaseArgs e
      return e
    | f => if isErased f then as.forM evaluated; return ◾ else return e
  | _ => return e
where
  normSrcLazy (e : Expr) : CM Expr := withReader ({ · with strict := false }) (normSrc e)

def mark (y : FVarId) (i : Nat) : CM Unit := do
  let ctx ← read
  modify fun s => { s with trail := s.trail.push y }
  if ctx.strict && ctx.scope == i then modify fun s => { s with marked := s.marked.insert y }

/-- Unfolds the head of the target expression `t`. -/
partial def normTgt (t : Expr) : CM Expr := do
  let as := t.getAppArgs
  match t.getAppFn with
  | .fvar y =>
    let some (i, v) := (← get).defs[y]? | return t
    mark y i
    let (v, zs) ← match (← get).heads[y]? with
      | some r => pure r
      | none =>
        let trail := (← get).trail
        modify ({ · with trail := #[] })
        let v ← withReader (fun _ => { scope := i, strict := false }) (normTgt v)
        let r := (v, (← get).trail)
        modify fun s => { s with trail, heads := s.heads.insert y r }
        pure r
    for z in zs do if let some (j, _) := (← get).defs[z]? then mark z j
    if as.isEmpty then return v else normTgt (mkAppN v as)
  | .lam _ _ b _ =>
    if as.isEmpty then return t
    normTgt (← openLets (← read).scope ((mkAppN (b.instantiate1 as[0]!) as[1:])))
  | .letE .. => normTgt (mkAppN (← openLets (← read).scope t.getAppFn) as)
  | .const .. => pushCaseArgs t
  | f => if isErased f then return ◾ else return t

/-- Expressions whose evaluation terminates without a call. -/
def isValueDef (v : Expr) : CM Bool := do
  match v with
  | .lam .. | .lit _ | .fvar _ => return true
  | _ =>
    if isErased v then return true
    let .const c _ := v.getAppFn | return false
    if (← cases? c).isSome then return false
    match ← declOf c with
    | some d => return d.valueAt v.getAppNumArgs
    | none => forallTelescopeReducing (← inferType (← mkConstWithLevelParams c)) fun xs _ =>
      return v.getAppNumArgs < xs.size

partial def isLambdaDef (v : Expr) : CM Bool := do
  match v with
  | .lam .. => return true
  | .fvar y => match (← get).defs[y]? with
    | some (_, v) => isLambdaDef v
    | none => return false
  | _ => return false

def spend : CM Unit := do
  let n := (← get).steps
  if n > 40000 then throwError "budget"
  modify fun s => { s with steps := n + 1 }

def ctorOf? (e : Expr) : CM (Option (Name × Array Expr)) := do
  match e with
  | .lit (.natVal 0) => return some (``Nat.zero, #[])
  | .lit (.natVal (n + 1)) => return some (``Nat.succ, #[.lit (.natVal n)])
  | _ =>
    let .const k _ := e.getAppFn | return none
    let some (.ctorInfo cv) := (← getEnv).find? k | return none
    if e.getAppNumArgs != cv.numParams + cv.numFields then return none
    return some (k, e.getAppArgs[cv.numParams:].toArray)

def head (e : Expr) : MessageData :=
  match e.getAppFn with
  | .const c _ => m!"{c}/{e.getAppNumArgs}"
  | .fvar _ => m!"fvar/{e.getAppNumArgs}"
  | .lam .. => "lam"
  | .lit _ => "lit"
  | .proj S i _ => m!"proj {S} {i}"
  | f => if isErased f then "◾" else "other"

mutual
partial def cmp (a t : Expr) : CM Unit := do
  spend
  let ctx ← read
  let key := (a, t, ctx.scope, ctx.strict)
  if (← get).memo.contains key then return
  cmpCore a t
  modify fun s => { s with memo := s.memo.insert key }

partial def cmpCore (a t : Expr) : CM Unit := do
  let t' ← normTgt t
  let a ← normSrc a
  if a.isFVar && a == t' then return
  if t'.isAppOf ``lcUnreachable then
    if ← stuck a then note `unreach; return
    throwError "unreachable code for {head a}"
  match a, t' with
  | .lam _ _ b _, .lam _ _ b' _ => let x := .fvar (← fresh); cmpScope (b.instantiate1 x) (b'.instantiate1 x)
  | .lam _ _ b _, _ =>
    if isErased t' then throwError "erased function"
    unless ← isValueDef t' do throwError "η-expansion of the call {head t'}"
    note `etaTgt
    let x ← fresh
    modify fun s => { s with etaVars := s.etaVars.insert x }
    cmpScope (b.instantiate1 (.fvar x)) (.app t' (.fvar x))
  | _, .lam _ _ b' _ =>
    if isErased a then throwError "erased only in the source"
    note `etaSrc; let x := .fvar (← fresh); cmpScope (.app a x) (b'.instantiate1 x)
  | .lit l, .lit l' => unless l == l' do throwError "literal"
  | .proj S i e, .proj S' i' e' =>
    unless S == S' && i == i' do throwError "projection {S} {i} / {S'} {i'}"
    cmp e e'
  | _, _ =>
    if isErased a && isErased t' then return
    if isErased a then
      if let .fvar x := t' then if (← get).etaVars.contains x then note `etaErased; return
      throwError "erased only in the source: target {head t'}"
    if isErased t' then throwError "erased only in the target: source {head a}"
    let as := a.getAppArgs
    let bs := t'.getAppArgs
    if let .const c _ := a.getAppFn then
      if let some (k, ks) ← cases? c then
        if as.size == k + 1 + ks.length then
          if t'.isAppOf c && bs.size == as.size then
            cmp as[k]! bs[k]!
            for i in [0:ks.length] do
              let nf := ks[i]!.2
              let xs ← (Array.range nf).mapM fun _ => return Expr.fvar (← fresh)
              cmpScope (as[k + 1 + i]!.beta xs) (bs[k + 1 + i]!.beta xs)
            return
          if let some (c, fs) ← ctorOf? (← normSrc as[k]!) then
            if let some i := ks.findIdx? (·.1 == c) then
              note `iota
              return ← cmp (mkAppN as[k + 1 + i]! fs) t'
    let sameHead := match a.getAppFn, t'.getAppFn with
      | .const c _, .const c' _ => c == c'
      | .fvar x, .fvar y => x == y
      | .proj .., .proj .. => true
      | _, _ => false
    unless sameHead && as.size == bs.size do throwError "source {head a}, target {head t'}"
    if a.getAppFn.isProj then cmp a.getAppFn t'.getAppFn
    let strict ← match a.getAppFn with
      | .const c _ => do
        match ← declOf c with
        | some d => pure (d.strictAt 0)
        | none => pure true
      | _ => pure true
    withReader (fun ctx => { ctx with strict := ctx.strict && strict }) do
      for x in as, y in bs do cmp x y

/-- Compares `a` with `t` in a new scope and checks the `let`s of that scope. -/
partial def cmpScope (a t : Expr) : CM Unit := do
  let i := (← get).nextScope
  modify fun s => { s with nextScope := i + 1 }
  withReader (fun _ => { scope := i, strict := true }) do
    let t ← openLets i t
    cmp a t
    let mut done : FVarIdSet := {}
    let mut unmatched : Array FVarId := #[]
    repeat
      let ys := ((← get).lets.getD i #[]).filter (!done.contains ·)
      let mut progress := false
      unmatched := #[]
      for y in ys.reverse do
        let some (_, v) := (← get).defs[y]? | continue
        if ← justified i y v then
          done := done.insert y
          progress := true
        else unmatched := unmatched.push y
      unless progress do break
    for y in unmatched do
      let some (_, v) := (← get).defs[y]? | continue
      unless ← isValueDef v do throwError "let without a source evaluation: {head v}"
      unless ← isLambdaDef v do note `valueLet

/-- The source evaluates the value `v` of the target `let` `y` in scope `i`, or `v` is a lambda. -/
partial def justified (i : Nat) (y : FVarId) (v : Expr) : CM Bool := do
  if (← get).marked.contains y then return true
  if v.isLambda then return true
  for x in (← get).extras.getD i #[] do
    let s ← get
    try cmp x (.fvar y); return true
    catch ex =>
      if (← ex.toMessageData.toString) == "budget" then throw ex
      set { s with steps := (← get).steps }
  return false

/-- The evaluation of `a` reaches an expression that has no value. -/
partial def stuck (a : Expr) : CM Bool := do
  spend
  let a ← normSrc a
  if a.isAppOf ``lcUnreachable then return true
  let as := a.getAppArgs
  match a.getAppFn with
  | .const c _ =>
    if let some (k, ks) ← cases? c then
      if as.size > k then
        if ks.isEmpty then return true
        if ← stuck as[k]! then return true
        if let some (c, fs) ← ctorOf? (← normSrc as[k]!) then
          if let some i := ks.findIdx? (·.1 == c) then return ← stuck (mkAppN as[k + 1 + i]! fs)
      return false
    as.anyM stuck
  | .proj _ _ e => stuck e <||> as.anyM stuck
  | .fvar _ => as.anyM stuck
  | _ => return false
end

structure Report where
  result : Except String Unit
  rules : NameSet
  steps : Nat

/-- Compares closed expressions. -/
def convert (e e' : Expr) : MetaM Report := do
  let act : CM (Except String Unit) := do
    try cmpScope e e'; return .ok ()
    catch ex => return .error (← ex.toMessageData.toString)
  let (r, s) ← (act.run {}).run {}
  return ⟨r, s.rules, s.steps⟩

end OpSem.Checker
