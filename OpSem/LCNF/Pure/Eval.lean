import OpSem.LCNF.Pure.Val
import OpSem.Machine.Run
open Lean Lean.Compiler.LCNF

namespace OpSem

namespace LCNF.Pure

variable (Γ : Decls)

mutual
def eval (fuel : Nat) (c : Code .pure) (σ : Env) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match c with
  | .let d k => do eval n k (Env.set σ d.fvarId (← evalLet n d.value σ))
  | .fun (.mk f _ ps _ b) k | .jp (.mk f _ ps _ b) k => eval n k (Env.set σ f (.clo σ (paramIds ps, b)))
  | .jmp j as => do
    let .clo σ' (ps, b) ← σ j | .stuck
    let vs ← Env.args σ as
    if vs.length = ps.length then eval n b (Env.bind σ' ps vs) else .stuck
  | .cases (.mk _ _ x alts) => do
    let (k, vs) ← view (altCtors alts.toList) (← σ x)
    let (ps, b) ← altFor k alts.toList
    eval n b (Env.bind σ ps vs)
  | .return x => σ x
  | .unreach _ => .stuck

def evalLet (fuel : Nat) (e : LetValue .pure) (σ : Env) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match e with
  | .erased => return .erased
  | .lit l => return .lit l
  | .proj _ i x => do field i (← σ x)
  | .fvar f as => do applyN n (← σ f) (← Env.args σ as)
  | .const c _ as => do
    let vs ← Env.args σ as
    applyN n (← const n c) vs

def const (fuel : Nat) (c : Name) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  do match ← Γ c with
  | .defn ([], b) => eval n b (fun _ => none)
  | .defn f => return .clo (fun _ => none) f
  | d => construct d c []

/-- Application to one argument. A function runs when it receives its last parameter. -/
def apply (fuel : Nat) (f a : Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match f with
  | .erased => return .erased
  | .clo σ ([p], b) => eval n b (Env.set σ p a)
  | .clo σ (p :: ps, b) => return .clo (Env.set σ p a) (ps, b)
  | .pap c as => do construct (← Γ c) c (as ++ [a])
  | _ => .stuck

def applyN (fuel : Nat) (f : Val) (as : List Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match as with
  | [] => return f
  | a :: as => do applyN n (← apply n f a) as
end

end LCNF.Pure

end OpSem
