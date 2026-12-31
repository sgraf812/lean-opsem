import Lean
import OpSem.Expr.Val
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

/-- The term `◾`. -/
def box : Expr := .mvar ⟨.anonymous⟩

/-- `e` under lambdas for its next `n` arguments. -/
def etaExpandN (e : Expr) (n : Nat) : MetaM Expr := do
  forallBoundedTelescope (← inferType e) n fun xs _ => mkLambdaFVars xs (mkAppN e xs)

/-- `let x := m; k x` for each alternative `m`, which becomes a term with a lambda for each of its
`n` arguments. -/
def withAlts (ms : List (Expr × Nat)) (k : List Expr → MetaM Expr) : MetaM Expr := do
  let (m, n) :: ms := ms | k []
  let m ← forallBoundedTelescope (← inferType m) n fun xs _ => mkLambdaFVars xs (m.beta xs)
  withLetDecl `alt (← inferType m) m fun x => do mkLetFVars #[x] (← withAlts ms fun xs => k (x :: xs))

/-- A matcher with all its arguments, unfolded. -/
def unfoldMatcher (c : Name) (info : MatcherInfo) (us : List Level) (as : Array Expr) : MetaM Expr := do
  let i := info.getFirstDiscrPos
  let ns := Array.replicate info.numDiscrs 0 ++ info.altNumParams
  let ms := (as.extract i info.arity).zip ns
  let f := (← getConstInfo c).instantiateValueLevelParams! us
  withAlts ms.toList fun xs => return f.beta (as.extract 0 i ++ xs.toArray ++ as.extract info.arity)

/-- A sparse `casesOn` with all its arguments as a `casesOn`: each constructor without its own
alternative calls the default alternative. -/
def fullCasesOn (info : SparseCasesOnInfo) (us : List Level) (as : Array Expr) : MetaM Expr := do
  let alts := as.extract (info.majorPos + 1) info.arity
  withAlts [(alts.back!, 1)] fun ds => do
    let other := mkApp ds.head! (mkApp (.const ``lcProof []) (← whnf (← inferType alts.back!)).bindingDomain!)
    let mut e := mkAppN (.const (mkCasesOnName info.indName) us) (as.extract 0 (info.majorPos + 1))
    for k in (← getConstInfoInduct info.indName).ctors do
      let minor ← match info.insterestingCtors.idxOf? k with
        | some i => pure alts[i]!
        | none =>
          let .forallE _ t _ _ ← whnf (← inferType e) | throwError "{k}"
          forallBoundedTelescope t (← getConstInfoCtor k).numFields fun xs _ => mkLambdaFVars xs other
      e := .app e minor
    return mkAppN e (as.extract info.arity as.size)

/-- The rewrites that `toLCNF` applies to an application of the constant `c`: matchers and other
derived eliminators unfold, `@[csimp]` lemmas replace, `@[macro_inline]` definitions unfold. -/
def rewriteHead? (c : Name) (us : List Level) (as : Array Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let unfold := return some ((← getConstInfo c).instantiateValueLevelParams! us |>.beta as)
  if let some c' := Compiler.isUnsafeRecName? c then return some (mkAppN (.const c' us) as)
  if let some info ← getMatcherInfo? c then
    if as.size < info.arity then return some (← etaExpandN (mkAppN (.const c us) as) (info.arity - as.size))
    return some (← unfoldMatcher c info us as)
  if isMatcherLikeCore env c then return ← unfold
  if let some info ← getSparseCasesOnInfo c then
    if as.size < info.arity then return some (← etaExpandN (mkAppN (.const c us) as) (info.arity - as.size))
    return some (← fullCasesOn info us as)
  if isCasesOnLike env c && !isCasesOnRecursor env c then return ← unfold
  if let some f ← Compiler.CSimp.replaceConstant? env (.const c us) then return some (mkAppN f as)
  if Compiler.hasMacroInlineAttribute env c then return ← unfold
  return none

/-- The declaration of a `casesOn` or of a recursor without recursive occurrences. -/
def elim? (c : Name) : MetaM (Option Expr.Decl) := do
  if isCasesOnRecursor (← getEnv) c then
    let .inductInfo iv ← getConstInfo c.getPrefix | return none
    let m := iv.numParams + 1 + iv.numIndices
    return some (.elim (m + 1 + iv.ctors.length) m (m + 1) (← fields iv.ctors))
  let some (.recInfo rv) := (← getEnv).find? c | return none
  let .inductInfo iv ← getConstInfo rv.getMajorInduct | return none
  if iv.isRec || rv.numMotives != 1 || (Compiler.getImplementedBy? (← getEnv) c).isSome then return none
  return some (.elim (rv.getMajorIdx + 1) rv.getMajorIdx (rv.numParams + 1) (← fields iv.ctors))
where fields ks := ks.mapM fun k => do
  let .ctorInfo cv ← getConstInfo k | throwError "{k}"
  return (k, cv.numFields)

/-- The number of arguments below which `toLCNF` η-expands an application of `c`. -/
def etaArity (c : Name) : MetaM Nat := do
  let env ← getEnv
  if let some n := [(``Quot.lift, 6), (``Quot.mk, 3), (``lcUnreachable, 1), (``withPtrEq, 5)].lookup c then return n
  if let some (.ctorInfo cv) := env.find? c then return cv.numParams + cv.numFields
  if let some (.elim arity ..) ← elim? c then return arity
  if isNoConfusion env c then return (getNoConfusionInfo env c).arity
  return 0

/-- `f` applied to proofs of its first `n` hypotheses. -/
def applyProofs (f : Expr) : Nat → MetaM Expr
  | 0 => return f
  | n + 1 => do
    let .forallE _ p _ _ ← whnf (← inferType f) | throwError "expected a hypothesis{indentExpr f}"
    applyProofs (f.beta #[mkApp (.const ``lcProof []) p]) n

/-- The rewrites that `toLCNF` applies to an elimination that needs no `cases` at run time, where `as`
has at least `etaArity c` arguments. -/
def reduceElim? (c : Name) (us : List Level) (as : Array Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let e := mkAppN (.const c us) as
  let unreachable := do
    let t ← inferType e
    return some (.app (.const ``lcUnreachable [← getLevel t]) t)
  if c matches ``Eq.recOn | ``Eq.ndrec | ``HEq.ndrec then
    return some ((← getConstInfo c).instantiateValueLevelParams! us |>.beta as)
  if let some (.elim arity _ minors ctors) ← elim? c then
    let some (_, n) := ctors.head? | return ← unreachable
    unless ← isInductivePredicateVal (← getConstInfoInduct c.getPrefix) do return none
    return some (mkAppN (← applyProofs as[minors]! n) (as.extract arity as.size))
  if isNoConfusion env c then
    let minor n := do
      let i := (getNoConfusionInfo env c).arity
      let some m := as[i]? | return some (← etaExpandN e 1)
      return some (mkAppN (← applyProofs m n) (as.extract (i + 1) as.size))
    match getNoConfusionInfo env c with
    | .perCtor _ n => return ← minor n
    | .regular _ l r =>
      let ctor i := do isConstructorApp? (← (← whnf as[i]!).toCtorIfLit)
      let (some k, some k') := (← ctor l, ← ctor r) | return none
      if k.name != k'.name then return ← unreachable
      return ← minor (← forallTelescope k.type fun xs _ =>
        (xs.extract k.numParams).foldlM (init := 0) fun n x => return if ← isProof x then n else n + 1)
  if let some p ← getProjectionFnInfo? c then
    unless isRuntimeBuiltinType p.ctorName.getPrefix do
      return some ((← getConstInfo c).instantiateValueLevelParams! us |>.beta as)
  return none

/-- The program that `toLCNF` compiles for `e`: types and proofs are `◾`, head constants are
rewritten, and each eliminator has all its arguments and a lambda for each field. -/
partial def prep (e : Expr) : MetaM Expr := do
  checkSystem "prep"
  if e matches .sort _ | .forallE .. then return box
  let t ← inferType e
  if ← isProp t <||> isTypeFormerType t then return box
  if let .const c us := e.getAppFn then
    let as := e.getAppArgs
    if let some e ← rewriteHead? c us as then return ← prep e
    let n ← etaArity c
    if as.size < n then return ← prep (← etaExpandN e (n - as.size))
    if let some e ← reduceElim? c us as then return ← prep e
    if let some (.elim _ _ minors ctors) ← elim? c then
      return mkAppN (.const c us) (← as.mapIdxM fun i a =>
        if i < minors then prep a else match ctors[i - minors]? with
          | some (_, n) => minor n a
          | none => prep a)
  match e with
  | .app f a => return .app (← prep' f) (← prep a)
  | .lam n t b bi => withLocalDecl n bi t fun x => return .lam n box ((← prep (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd => withLetDecl n t v fun x => return .letE n box (← prep v) ((← prep (b.instantiate1 x)).abstract #[x]) nd
  | .mdata m e => return .mdata m (← prep e)
  | .proj S i e => return .proj S i (← prep e)
  | e => return e
where
  /-- A minor premise as `n` lambdas. -/
  minor (n : Nat) (m : Expr) : MetaM Expr := do
    forallBoundedTelescope (← inferType m) n fun xs _ => do
      if xs.size < n then throwError "minor premise with fewer than {n} arguments{indentExpr m}"
      let b := (← prep (m.beta xs)).abstract xs
      return xs.foldr (init := b) fun _ b => .lam `x box b .default
  /-- The function part of an application whose head is final. -/
  prep' : Expr → MetaM Expr
    | .app f a => return .app (← prep' f) (← prep a)
    | .const c us => return .const c us
    | f => prep f

end OpSem
