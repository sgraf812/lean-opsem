module

public import OpSem.Expr.Val

open Lean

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
  | delta : Δ.decl c = some (.defn b) →
      Step (.eval (.const c us) ρ κ) (.eval b {} κ)
  | const : Δ.decl c = some d → construct d c [] = some v →
      Step (.eval (.const c us) ρ κ) (.ret v κ)
  | app : Δ.elimApp? (.app f a) = none → Step (.eval (.app f a) ρ κ) (.eval f ρ (.arg a ρ :: κ))
  | arg : Step (.ret f (.arg a ρ :: κ)) (.eval a ρ (.fn f :: κ))
  | beta : Step (.ret a (.fn (.clo ρ b) :: κ)) (.eval b (ρ.push a) κ)
  | erased : Step (.ret a (.fn .erased :: κ)) (.ret .erased κ)
  | pap : Δ.decl c = some d → construct d c (as ++ [a]) = some v →
      Step (.ret a (.fn (.pap c as) :: κ)) (.ret v κ)
  | letE : Step (.eval (.letE x t e b nd) ρ κ) (.eval e ρ (.letE b ρ :: κ))
  | zeta : Step (.ret v (.letE b ρ :: κ)) (.eval b (ρ.push v) κ)
  | projE : Step (.eval (.proj S i e) ρ κ) (.eval e ρ (.proj S i :: κ))
  | proj : v.field? S i = some w → Step (.ret v (.proj S i :: κ)) (.ret w κ)
  | elim : Δ.elimApp? e = some (major, alts) → Step (.eval e ρ κ) (.eval major ρ (.elim alts ρ :: κ))
  | iota : selectAlt alts v = some (b, vs) → Step (.ret v (.elim alts ρ :: κ)) (.eval b (ρ.pushN vs) κ)

def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

@[grind =] theorem State.isFinal_eval : (State.eval e ρ κ).isFinal = false := rfl
@[grind =] theorem State.isFinal_nil : (State.ret v []).isFinal = true := rfl
@[grind =] theorem State.isFinal_cons : (State.ret v (F :: κ)).isFinal = false := rfl

def State.init (c : Name) : State := .eval (.const c []) {} []

end Expr

end OpSem
