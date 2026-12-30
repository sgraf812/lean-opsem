module

public import OpSem.Expr.Val
public import OpSem.Run

open Lean

@[expose] public section

namespace OpSem

namespace Expr

variable (Δ : Decls)

mutual
/-- The outcome of `e` in the environment `ρ` with the fuel in the last argument. -/
@[grind] def eval (e : Expr) (ρ : Env Val) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match Δ.elimApp? e with
    | some (major, alts) => do
      let (b, vs) ← selectAlt alts (← eval major ρ n)
      eval b (ρ.pushN vs) n
    | none => match e with
      | .bvar i => ρ.bvars[i]?
      | .fvar x => ρ.fvars x
      | .lit l => return .lit l
      | .lam _ _ b _ => return .clo ρ b
      | .sort _ | .forallE .. | .mvar _ => return .erased
      | .mdata _ e => eval e ρ n
      | .letE _ _ e b _ => do eval b (ρ.push (← eval e ρ n)) n
      | .proj S i s => do (← eval s ρ n).field? S i
      | .const c _ => do
        match ← Δ.decls c with
        | .defn b => eval b {} n
        | d => d.mkConstApp? c []
      | .app f a => do apply (← eval f ρ n) (← eval a ρ n) n

@[grind] def apply (f a : Val) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match f with
    | .erased => return .erased
    | .clo ρ b => eval b (ρ.push a) n
    | .pap c as => do (← Δ.decls c).mkConstApp? c (as ++ [a])
    | _ => .stuck
end

end Expr

end OpSem
