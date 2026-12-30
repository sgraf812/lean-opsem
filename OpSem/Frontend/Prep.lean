import Lean
import OpSem.Expr.Val
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

/-- The rewrites that `toLCNF` applies to an application of the constant `c`: matchers and other
derived eliminators unfold, `@[csimp]` lemmas replace, `@[macro_inline]` definitions unfold. -/
def rewriteHead? (c : Name) (us : List Level) (as : Array Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let unfold := return some ((← getConstInfo c).instantiateValueLevelParams! us |>.beta as)
  if let some c' := Compiler.isUnsafeRecName? c then return some (mkAppN (.const c' us) as)
  if isMatcherCore env c || isMatcherLikeCore env c then return ← unfold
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
rewritten, and each `cases` has all its arguments. -/
partial def prep (e : Expr) : MetaM Expr := do
  if e matches .sort _ | .forallE .. then return .mvar ⟨.anonymous⟩
  let t ← inferType e
  if (← isProp t) || (← isTypeFormerType t) then return .mvar ⟨.anonymous⟩
  if let .const c us := e.getAppFn then
    let as := e.getAppArgs
    if let some e ← rewriteHead? c us as then return ← prep e
    if let some { arity := n, .. } ← elim? c then
      if as.size < n then return ← prep (← forallBoundedTelescope t (n - as.size) fun xs _ =>
        mkLambdaFVars xs (mkAppN e xs))
  match e with
  | .app f a => return .app (← prep' f) (← prep a)
  | .lam n t b bi => withLocalDecl n bi t fun x => return .lam n t ((← prep (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd => withLetDecl n t v fun x => return .letE n t (← prep v) ((← prep (b.instantiate1 x)).abstract #[x]) nd
  | .mdata m e => return .mdata m (← prep e)
  | .proj S i e => return .proj S i (← prep e)
  | e => return e
where
  /-- The function part of an application whose head is final. -/
  prep' : Expr → MetaM Expr
    | .app f a => return .app (← prep' f) (← prep a)
    | .const c us => return .const c us
    | f => prep f

end OpSem
