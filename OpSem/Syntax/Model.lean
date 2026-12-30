import Lean.Expr
open Lean

namespace OpSem

deriving instance DecidableEq for LevelMVarId
deriving instance DecidableEq for Level
deriving instance DecidableEq for Literal
deriving instance DecidableEq for FVarId
deriving instance DecidableEq for MVarId
deriving instance DecidableEq for BinderInfo

/-- The erasure token `◾`, represented by the `Expr.mvar` case that compilation leaves unused. -/
def erased : Expr := .mvar ⟨.anonymous⟩

scoped notation "◾" => OpSem.erased

@[simp] theorem mvar_anonymous : Expr.mvar ⟨.anonymous⟩ = ◾ := rfl

@[simp] theorem erased_ne_const : ◾ ≠ Expr.const c us := nofun

@[simp] theorem getAppFn_erased : (◾ : Expr).getAppFn = ◾ := rfl

@[simp] theorem bvar_ne_erased : Expr.bvar i ≠ ◾ := nofun

@[simp] theorem fvar_ne_erased : Expr.fvar x ≠ ◾ := nofun

@[simp] theorem sort_ne_erased : Expr.sort u ≠ ◾ := nofun

@[simp] theorem const_ne_erased : Expr.const c us ≠ ◾ := nofun

@[simp] theorem app_ne_erased : Expr.app f a ≠ ◾ := nofun

@[simp] theorem lam_ne_erased : Expr.lam n t b bi ≠ ◾ := nofun

@[simp] theorem forallE_ne_erased : Expr.forallE n t b bi ≠ ◾ := nofun

@[simp] theorem letE_ne_erased : Expr.letE n t v b nd ≠ ◾ := nofun

@[simp] theorem lit_ne_erased : Expr.lit l ≠ ◾ := nofun

@[simp] theorem mdata_ne_erased : Expr.mdata m e ≠ ◾ := nofun

@[simp] theorem proj_ne_erased : Expr.proj S i e ≠ ◾ := nofun


namespace Model

def liftLooseBVars (s d : Nat) : Expr → Expr
  | .bvar i => if s ≤ i then .bvar (i + d) else .bvar i
  | .app f a => .app (liftLooseBVars s d f) (liftLooseBVars s d a)
  | .lam n t b bi => .lam n (liftLooseBVars s d t) (liftLooseBVars (s + 1) d b) bi
  | .forallE n t b bi => .forallE n (liftLooseBVars s d t) (liftLooseBVars (s + 1) d b) bi
  | .letE n t v b nd =>
    .letE n (liftLooseBVars s d t) (liftLooseBVars s d v) (liftLooseBVars (s + 1) d b) nd
  | .mdata m e => .mdata m (liftLooseBVars s d e)
  | .proj S i e => .proj S i (liftLooseBVars s d e)
  | e => e

def instantiateAt (subst : List Expr) (k : Nat) : Expr → Expr
  | .bvar i =>
    if i < k then .bvar i
    else match subst[i - k]? with
      | some v => liftLooseBVars 0 k v
      | none => .bvar (i - subst.length)
  | .app f a => .app (instantiateAt subst k f) (instantiateAt subst k a)
  | .lam n t b bi => .lam n (instantiateAt subst k t) (instantiateAt subst (k + 1) b) bi
  | .forallE n t b bi => .forallE n (instantiateAt subst k t) (instantiateAt subst (k + 1) b) bi
  | .letE n t v b nd =>
    .letE n (instantiateAt subst k t) (instantiateAt subst k v) (instantiateAt subst (k + 1) b) nd
  | .mdata m e => .mdata m (instantiateAt subst k e)
  | .proj S i e => .proj S i (instantiateAt subst k e)
  | e => e

def instantiate (e : Expr) (subst : List Expr) : Expr := instantiateAt subst 0 e

def instantiate1 (e v : Expr) : Expr := instantiate e [v]

def instantiateLevelParams (ps : List Name) (us : List Level) : Expr → Expr
  | .sort u => .sort (u.instantiateParams ps us)
  | .const c vs => .const c (vs.map (·.instantiateParams ps us))
  | .app f a => .app (instantiateLevelParams ps us f) (instantiateLevelParams ps us a)
  | .lam n t b bi => .lam n (instantiateLevelParams ps us t) (instantiateLevelParams ps us b) bi
  | .forallE n t b bi =>
    .forallE n (instantiateLevelParams ps us t) (instantiateLevelParams ps us b) bi
  | .letE n t v b nd =>
    .letE n (instantiateLevelParams ps us t) (instantiateLevelParams ps us v)
      (instantiateLevelParams ps us b) nd
  | .mdata m e => .mdata m (instantiateLevelParams ps us e)
  | .proj S i e => .proj S i (instantiateLevelParams ps us e)
  | e => e

def getAppLevels : Expr → List Level
  | .app f _ => getAppLevels f
  | .const _ us => us
  | _ => []

def getAppArgs : Expr → List Expr
  | .app f a => getAppArgs f ++ [a]
  | _ => []

def mkAppN (f : Expr) (args : List Expr) : Expr := args.foldl .app f

def lamArity : Expr → Nat
  | .lam _ _ b _ => lamArity b + 1
  | _ => 0

theorem getAppLevels_eq (h : e.getAppFn = .const c us) : getAppLevels e = us := by
  induction e with
  | app f a ih _ => exact ih h
  | const => cases h; rfl
  | _ => simp [Expr.getAppFn] at h

def lams : List (Name × Expr × BinderInfo) → Expr → Expr
  | [], b => b
  | (n, t, bi) :: ts, b => .lam n t (lams ts b) bi

end Model

end OpSem
