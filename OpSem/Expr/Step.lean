module

public import OpSem.Expr.Val
public import OpSem.Relation.Steps

open Lean Relation

@[expose] public section

namespace OpSem

namespace Expr

variable (Δ : Decls)

/-- What remains to do with a returned value. `arg a ρ` waits for a function, `fn f` for its argument. -/
inductive Frame where
  | arg (a : Expr) (ρ : Env Val)
  | fn (f : Val)
  | letE (body : Expr) (ρ : Env Val)
  | proj (S : Name) (i : Nat)
  | elim (alts : List Alt) (ρ : Env Val)

/-- The states of a CEK machine. -/
inductive State where
  | eval (e : Expr) (ρ : Env Val) (κ : List Frame)
  | ret (v : Val) (κ : List Frame)

inductive Step : State → State → Prop
  | bvar : ρ.bvars[i]? = some v → Step (.eval (.bvar i) ρ κ) (.ret v κ)
  | fvar : ρ.fvars x = some v → Step (.eval (.fvar x) ρ κ) (.ret v κ)
  | lit : Step (.eval (.lit l) ρ κ) (.ret (.lit l) κ)
  | lam : Step (.eval (.lam x t b bi) ρ κ) (.ret (.clo ρ b) κ)
  | sort : Step (.eval (.sort u) ρ κ) (.ret .erased κ)
  | forallE : Step (.eval (.forallE x t b bi) ρ κ) (.ret .erased κ)
  | mvar : Step (.eval (.mvar m) ρ κ) (.ret .erased κ)
  | mdata : Step (.eval (.mdata m e) ρ κ) (.eval e ρ κ)
  | delta : Δ.decls c = some (.defn b) →
      Step (.eval (.const c us) ρ κ) (.eval b {} κ)
  | ctorOrPrim : Δ.decls c = some d → d.mkConstApp? c [] = some v →
      Step (.eval (.const c us) ρ κ) (.ret v κ)
  | app : Δ.elimApp? (.app f a) = none → Step (.eval (.app f a) ρ κ) (.eval f ρ (.arg a ρ :: κ))
  | arg : Step (.ret f (.arg a ρ :: κ)) (.eval a ρ (.fn f :: κ))
  | beta : Step (.ret a (.fn (.clo ρ b) :: κ)) (.eval b (ρ.push a) κ)
  | erased : Step (.ret a (.fn .erased :: κ)) (.ret .erased κ)
  | pap : Δ.decls c = some d → d.mkConstApp? c (as ++ [a]) = some v →
      Step (.ret a (.fn (.pap c as) :: κ)) (.ret v κ)
  | letE : Step (.eval (.letE x t e b nd) ρ κ) (.eval e ρ (.letE b ρ :: κ))
  | zeta : Step (.ret v (.letE b ρ :: κ)) (.eval b (ρ.push v) κ)
  | projE : Step (.eval (.proj S i e) ρ κ) (.eval e ρ (.proj S i :: κ))
  | proj : Δ.structCtor S = some k → v.field? k i = some w → Step (.ret v (.proj S i :: κ)) (.ret w κ)
  | elim : Δ.elimApp? (.app f a) = some (major, alts) →
      Step (.eval (.app f a) ρ κ) (.eval major ρ (.elim alts ρ :: κ))
  | iota : selectAlt alts v = some (b, vs) → Step (.ret v (.elim alts ρ :: κ)) (.eval b (ρ.pushN vs) κ)

section
variable {Δ : Decls}

grind_pattern Step.bvar => Step Δ, State.eval (.bvar i) ρ κ, some v
grind_pattern Step.fvar => Step Δ, State.eval (.fvar x) ρ κ, some v
grind_pattern Step.lit => Step Δ, State.eval (.lit l) ρ κ
grind_pattern Step.lam => Step Δ, State.eval (.lam x t b bi) ρ κ
grind_pattern Step.sort => Step Δ, State.eval (.sort u) ρ κ
grind_pattern Step.forallE => Step Δ, State.eval (.forallE x t b bi) ρ κ
grind_pattern Step.mvar => Step Δ, State.eval (.mvar m) ρ κ
grind_pattern Step.mdata => Step Δ, State.eval (.mdata m e) ρ κ
grind_pattern Step.delta => Step Δ, State.eval (.const c us) ρ κ, some (Decl.defn b)
grind_pattern Step.ctorOrPrim => Step Δ, State.eval (.const c us) ρ κ, some d, d.mkConstApp? c [], some v
grind_pattern Step.app => Step Δ, State.eval (.app f a) ρ κ
grind_pattern Step.arg => Step Δ, State.ret f (.arg a ρ :: κ)
grind_pattern Step.beta => Step Δ, State.ret a (.fn (.clo ρ b) :: κ)
grind_pattern Step.erased => Step Δ, State.ret a (.fn .erased :: κ)
grind_pattern Step.pap => Step Δ, State.ret a (.fn (.pap c as) :: κ), some d, d.mkConstApp? c (as ++ [a]), some v
grind_pattern Step.letE => Step Δ, State.eval (.letE x t e b nd) ρ κ
grind_pattern Step.zeta => Step Δ, State.ret v (.letE b ρ :: κ)
grind_pattern Step.projE => Step Δ, State.eval (.proj S i e) ρ κ
grind_pattern Step.proj => Step Δ, State.ret v (.proj S i :: κ), v.field? k i, some w
grind_pattern Step.elim => Step Δ, State.eval (.app f a) ρ κ, some (major, alts)
grind_pattern Step.iota => Step Δ, State.ret v (.elim alts ρ :: κ), some (b, vs)

theorem Step.not_normal (h : Step Δ s t) (h' : Normal (Step Δ) s) : False := h'.not_rel h
grind_pattern Step.not_normal => Normal (Step Δ) s, Step Δ s t

@[grind =] theorem normal_bvar : Normal (Step Δ) (.eval (.bvar i) ρ κ) ↔ ρ.bvars[i]? = none := by normal_by_cases Step
@[grind =] theorem normal_fvar : Normal (Step Δ) (.eval (.fvar x) ρ κ) ↔ ρ.fvars x = none := by normal_by_cases Step
@[grind =] theorem normal_const : Normal (Step Δ) (.eval (.const c us) ρ κ) ↔
    ∀ d, Δ.decls c = some d → (∀ b, d ≠ .defn b) ∧ d.mkConstApp? c [] = none := by normal_by_cases Step
@[grind =] theorem normal_proj : Normal (Step Δ) (.ret v (.proj S i :: κ)) ↔
    ∀ k, Δ.structCtor S = some k → v.field? k i = none := by normal_by_cases Step
@[grind =] theorem normal_elim : Normal (Step Δ) (.ret v (.elim alts ρ :: κ)) ↔ selectAlt alts v = none := by normal_by_cases Step
@[grind =] theorem normal_pap : Normal (Step Δ) (.ret a (.fn (.pap c as) :: κ)) ↔
    ∀ d, Δ.decls c = some d → d.mkConstApp? c (as ++ [a]) = none := by normal_by_cases Step
@[grind .] theorem normal_fn_lit : Normal (Step Δ) (.ret a (.fn (.lit l) :: κ)) := by normal_by_cases Step
@[grind .] theorem normal_fn_data : Normal (Step Δ) (.ret a (.fn (.data k vs) :: κ)) := by normal_by_cases Step

theorem Step.deterministic : Deterministic (Step Δ) := by
  intro s t u h h'
  grind [cases Step]

end

@[grind] def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

theorem State.normal_of_isFinal {Δ : Decls} {s : State} (h : s.isFinal) : Normal (Step Δ) s := by
  rintro ⟨t, h'⟩
  grind [cases Step]

def State.init (c : Name) : State := .eval (.const c []) {} []

end Expr

end OpSem
