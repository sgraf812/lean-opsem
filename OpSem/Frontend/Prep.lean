import Lean
import OpSem.Expr.Val
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

/-- A sparse `casesOn` with all its arguments as a `casesOn`: each constructor without its own
alternative gets the default alternative. -/
def fullCasesOn (info : SparseCasesOnInfo) (us : List Level) (as : Array Expr) : MetaM Expr := do
  let alts := as.extract (info.majorPos + 1) info.arity
  let other ← mkAppM' alts.back! #[.app (.const ``lcProof []) (← whnf (← inferType alts.back!)).bindingDomain!]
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
  if isMatcherCore env c || isMatcherLikeCore env c then return ← unfold
  if let some info ← getSparseCasesOnInfo c then
    if as.size < info.arity then
      let e := mkAppN (.const c us) as
      return some (← forallBoundedTelescope (← inferType e) (info.arity - as.size) fun xs _ => mkLambdaFVars xs (mkAppN e xs))
    return some (← fullCasesOn info us as)
  if isCasesOnLike env c && !isCasesOnRecursor env c then return ← unfold
  if let some f ← Compiler.CSimp.replaceConstant? env (.const c us) then return some (mkAppN f as)
  if Compiler.hasMacroInlineAttribute env c then return ← unfold
  return none

/-- The `cases` declaration of a `casesOn` or of a recursor without recursive occurrences. -/
def elim? (c : Name) : MetaM (Option Expr.Elim) := do
  if isCasesOnRecursor (← getEnv) c then
    let .inductInfo iv ← getConstInfo c.getPrefix | return none
    let m := iv.numParams + 1 + iv.numIndices
    return some ⟨m + 1 + iv.ctors.length, m, m + 1, ← fields iv.ctors⟩
  let some (.recInfo rv) := (← getEnv).find? c | return none
  let .inductInfo iv ← getConstInfo rv.getMajorInduct | return none
  if iv.isRec then return none
  return some ⟨rv.getMajorIdx + 1, rv.getMajorIdx, rv.numParams + 1, ← fields iv.ctors⟩
where fields ks := ks.mapM fun k => do
  let .ctorInfo cv ← getConstInfo k | throwError "{k}"
  return (k, cv.numFields)

/-- The program that `toLCNF` compiles for `e`: types and proofs are `◾`, head constants are
rewritten, and each eliminator has all its arguments and a lambda for each field. -/
partial def prep (e : Expr) : MetaM Expr := do
  if e matches .sort _ | .forallE .. then return .mvar ⟨.anonymous⟩
  let t ← inferType e
  if (← isProp t) || (← isTypeFormerType t) then return .mvar ⟨.anonymous⟩
  if let .const c us := e.getAppFn then
    let as := e.getAppArgs
    if let some e ← rewriteHead? c us as then return ← prep e
    if let some r ← elim? c then
      if as.size < r.arity then return ← prep (← forallBoundedTelescope t (r.arity - as.size) fun xs _ =>
        mkLambdaFVars xs (mkAppN e xs))
      return mkAppN (.const c us) (← as.mapIdxM fun i a =>
        if i < r.minors then prep a else match r.ctors[i - r.minors]? with
          | some (_, n) => minor n a
          | none => prep a)
  match e with
  | .app f a => return .app (← prep' f) (← prep a)
  | .lam n t b bi => withLocalDecl n bi t fun x => return .lam n t ((← prep (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd => withLetDecl n t v fun x => return .letE n t (← prep v) ((← prep (b.instantiate1 x)).abstract #[x]) nd
  | .mdata m e => return .mdata m (← prep e)
  | .proj S i e => return .proj S i (← prep e)
  | e => return e
where
  /-- A minor premise as `n` lambdas. -/
  minor (n : Nat) (m : Expr) : MetaM Expr := do
    forallBoundedTelescope (← inferType m) n fun xs _ => do
      if xs.size < n then throwError "minor premise with fewer than {n} arguments{indentExpr m}"
      let b := (← prep (m.beta xs)).abstract xs
      return xs.foldr (init := b) fun _ b => .lam `x (.mvar ⟨.anonymous⟩) b .default
  /-- The function part of an application whose head is final. -/
  prep' : Expr → MetaM Expr
    | .app f a => return .app (← prep' f) (← prep a)
    | .const c us => return .const c us
    | f => prep f

end OpSem
