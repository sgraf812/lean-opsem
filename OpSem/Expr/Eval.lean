import OpSem.Expr.Val
import OpSem.Machine.Run
open Lean

namespace OpSem

namespace Expr

variable (Δ : Decls)

mutual
def eval (fuel : Nat) (e : Expr) (ρ : Env Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match Δ.elimApp? e with
  | some (major, ks, minors) => do
    let (k, vs) ← view ks (← eval n major ρ)
    let minor ← minors[← (ks.map (·.1)).idxOf? k]?
    applyN n (← eval n minor ρ) vs
  | none => match e with
    | .bvar i => ρ.bvars[i]?
    | .fvar x => ρ.fvars x
    | .lit l => return .lit l
    | .lam _ _ b _ => return .clo ρ b
    | .sort _ | .forallE .. | .mvar _ => return .erased
    | .mdata _ e => eval n e ρ
    | .letE _ _ e b _ => do eval n b (ρ.push (← eval n e ρ))
    | .proj _ i s => do field i (← eval n s ρ)
    | .const c _ => do
      match ← Δ.decl c with
      | .defn b => eval n b {}
      | d => construct d c []
    | .app f a => do apply n (← eval n f ρ) (← eval n a ρ)

def apply (fuel : Nat) (f a : Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match f with
  | .erased => return .erased
  | .clo ρ b => eval n b (ρ.push a)
  | .pap c as => do construct (← Δ.decl c) c (as ++ [a])
  | _ => .stuck

def applyN (fuel : Nat) (f : Val) (as : List Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match as with
  | [] => return f
  | a :: as => do applyN n (← apply n f a) as
end

end Expr

end OpSem
