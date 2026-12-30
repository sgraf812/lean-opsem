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

@[grind cases] inductive Step : State → State → Prop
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
  | ctorOrPrim : Δ.decls c = some d → d.apply? c [] = some v →
      Step (.eval (.const c us) ρ κ) (.ret v κ)
  | app : Δ.elimApp? (.app f a) = none → Step (.eval (.app f a) ρ κ) (.eval f ρ (.arg a ρ :: κ))
  | arg : Step (.ret f (.arg a ρ :: κ)) (.eval a ρ (.fn f :: κ))
  | beta : Step (.ret a (.fn (.clo ρ b) :: κ)) (.eval b (ρ.push a) κ)
  | erased : Step (.ret a (.fn .erased :: κ)) (.ret .erased κ)
  | pap : Δ.decls c = some d → d.apply? c (as ++ [a]) = some v →
      Step (.ret a (.fn (.pap c as) :: κ)) (.ret v κ)
  | letE : Step (.eval (.letE x t e b nd) ρ κ) (.eval e ρ (.letE b ρ :: κ))
  | zeta : Step (.ret v (.letE b ρ :: κ)) (.eval b (ρ.push v) κ)
  | projE : Step (.eval (.proj S i e) ρ κ) (.eval e ρ (.proj S i :: κ))
  | proj : v.field? S i = some w → Step (.ret v (.proj S i :: κ)) (.ret w κ)
  | elim : Δ.elimApp? e = some (major, alts) → Step (.eval e ρ κ) (.eval major ρ (.elim alts ρ :: κ))
  | iota : selectAlt alts v = some (b, vs) → Step (.ret v (.elim alts ρ :: κ)) (.eval b (ρ.pushN vs) κ)

section
variable {Δ : Decls}

grind_pattern Step.bvar => Normal (Step Δ) (State.eval (.bvar i) ρ κ), some v
grind_pattern Step.fvar => Normal (Step Δ) (State.eval (.fvar x) ρ κ), some v
grind_pattern Step.lit => Normal (Step Δ) (State.eval (.lit l) ρ κ)
grind_pattern Step.lam => Normal (Step Δ) (State.eval (.lam x t b bi) ρ κ)
grind_pattern Step.sort => Normal (Step Δ) (State.eval (.sort u) ρ κ)
grind_pattern Step.forallE => Normal (Step Δ) (State.eval (.forallE x t b bi) ρ κ)
grind_pattern Step.mvar => Normal (Step Δ) (State.eval (.mvar m) ρ κ)
grind_pattern Step.mdata => Normal (Step Δ) (State.eval (.mdata m e) ρ κ)
grind_pattern Step.delta => Normal (Step Δ) (State.eval (.const c us) ρ κ), some (Decl.defn b)
grind_pattern Step.ctorOrPrim => Normal (Step Δ) (State.eval (.const c us) ρ κ), some d, d.apply? c [], some v
grind_pattern Step.app => Normal (Step Δ) (State.eval (.app f a) ρ κ)
grind_pattern Step.arg => Normal (Step Δ) (State.ret f (.arg a ρ :: κ))
grind_pattern Step.beta => Normal (Step Δ) (State.ret a (.fn (.clo ρ b) :: κ))
grind_pattern Step.erased => Normal (Step Δ) (State.ret a (.fn .erased :: κ))
grind_pattern Step.pap => Normal (Step Δ) (State.ret a (.fn (.pap c as) :: κ)), some d, d.apply? c (as ++ [a]), some v
grind_pattern Step.letE => Normal (Step Δ) (State.eval (.letE x t e b nd) ρ κ)
grind_pattern Step.zeta => Normal (Step Δ) (State.ret v (.letE b ρ :: κ))
grind_pattern Step.projE => Normal (Step Δ) (State.eval (.proj S i e) ρ κ)
grind_pattern Step.proj => Normal (Step Δ) (State.ret v (.proj S i :: κ)), some w
grind_pattern Step.elim => Normal (Step Δ) (State.eval e ρ κ), Δ.elimApp? e, some (major, alts)
grind_pattern Step.iota => Normal (Step Δ) (State.ret v (.elim alts ρ :: κ)), some (b, vs)

theorem Step.not_normal (h : Step Δ s t) (h' : Normal (Step Δ) s) : False := h'.not_rel h
grind_pattern Step.not_normal => Normal (Step Δ) s, Step Δ s t

theorem Step.deterministic : Deterministic (Step Δ) := by
  intro s t u h h'
  grind

end

@[grind] def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

theorem State.normal_of_isFinal {Δ : Decls} {s : State} (h : s.isFinal) : Normal (Step Δ) s := by
  rintro ⟨t, h'⟩
  grind

def State.init (c : Name) : State := .eval (.const c []) {} []

end Expr

end OpSem
