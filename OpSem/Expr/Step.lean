import OpSem.Expr.Val
open Lean

namespace OpSem

namespace Expr

variable (Δ : Decls)

/-- What remains to do with a returned value. `arg a ρ` waits for a function, `fn f` for its argument. -/
inductive Frame where
  | arg (a : Expr) (ρ : Env Val)
  | fn (f : Val)
  | letE (body : Expr) (ρ : Env Val)
  | proj (i : Nat)
  | elim (ctors : List (Name × Nat)) (minors : List Expr) (ρ : Env Val)

/-- The argument frame for the value `v`. -/
def Frame.value (v : Val) : Frame := .arg (.bvar 0) (Env.push {} v)

/-- The states of a CEK machine. -/
inductive State where
  | eval (e : Expr) (ρ : Env Val) (K : List Frame)
  | ret (v : Val) (K : List Frame)

inductive Step : State → State → Prop
  | bvar : ρ.bvars[i]? = some v → Step (.eval (.bvar i) ρ K) (.ret v K)
  | fvar : ρ.fvars x = some v → Step (.eval (.fvar x) ρ K) (.ret v K)
  | lit : Step (.eval (.lit l) ρ K) (.ret (.lit l) K)
  | lam : Step (.eval (.lam x t b bi) ρ K) (.ret (.clo ρ b) K)
  | sort : Step (.eval (.sort u) ρ K) (.ret .erased K)
  | forallE : Step (.eval (.forallE x t b bi) ρ K) (.ret .erased K)
  | mvar : Step (.eval (.mvar m) ρ K) (.ret .erased K)
  | mdata : Step (.eval (.mdata m e) ρ K) (.eval e ρ K)
  | delta : Δ.elimApp? (.const c us) = none → Δ.decl c = some (.defn b) →
      Step (.eval (.const c us) ρ K) (.eval b {} K)
  | const : Δ.elimApp? (.const c us) = none → Δ.decl c = some d → construct d c [] = some v →
      Step (.eval (.const c us) ρ K) (.ret v K)
  | app : Δ.elimApp? (.app f a) = none → Step (.eval (.app f a) ρ K) (.eval f ρ (.arg a ρ :: K))
  | arg : Step (.ret f (.arg a ρ :: K)) (.eval a ρ (.fn f :: K))
  | beta : Step (.ret a (.fn (.clo ρ b) :: K)) (.eval b (ρ.push a) K)
  | erased : Step (.ret a (.fn .erased :: K)) (.ret .erased K)
  | pap : Δ.decl c = some d → construct d c (as ++ [a]) = some v →
      Step (.ret a (.fn (.pap c as) :: K)) (.ret v K)
  | letE : Step (.eval (.letE x t e b nd) ρ K) (.eval e ρ (.letE b ρ :: K))
  | zeta : Step (.ret v (.letE b ρ :: K)) (.eval b (ρ.push v) K)
  | projE : Step (.eval (.proj S i e) ρ K) (.eval e ρ (.proj i :: K))
  | proj : field i v = some w → Step (.ret v (.proj i :: K)) (.ret w K)
  | elim : Δ.elimApp? e = some (major, ks, ms) → Step (.eval e ρ K) (.eval major ρ (.elim ks ms ρ :: K))
  | iota : view ks v = some (k, vs) → (ks.map (·.1)).idxOf? k = some i → ms[i]? = some m →
      Step (.ret v (.elim ks ms ρ :: K)) (.eval m ρ (vs.map .value ++ K))

def State.Final (s : State) : Prop := ∃ v, s = .ret v []

def State.init (c : Name) : State := .eval (.const c []) {} []

end Expr

end OpSem
