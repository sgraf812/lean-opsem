module

public import OpSem.LCNF.Pure.Val
public import OpSem.Run

open Lean Lean.Compiler.LCNF

@[expose] public section

namespace OpSem

namespace LCNF.Pure

variable (Γ : Decls)

mutual
/-- The outcome of `c` in the environment `σ` with the fuel in the last argument. -/
def eval (c : Code .pure) (σ : Env) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match c with
    | .let d k => do eval k (Env.set σ d.fvarId (← evalLet d.value σ n)) n
    | .fun (.mk f _ ps _ b) k | .jp (.mk f _ ps _ b) k => eval k (Env.set σ f (.clo σ (paramIds ps, b))) n
    | .jmp j as => do
      match ← σ j, ← Env.args σ as with
      | .clo σ' (ps, b), vs => if vs.length = ps.length then eval b (Env.setN σ' ps vs) n else .stuck
      | _, _ => .stuck
    | .cases (.mk T _ x alts) => do
      let ((ps, b), vs) ← selectAlt (Γ.ctors T) alts.toList (← σ x)
      eval b (Env.setN σ ps vs) n
    | .return x => σ x
    | .unreach _ => .stuck

def evalLet (e : LetValue .pure) (σ : Env) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match e with
    | .erased => return .erased
    | .lit l => return .lit l
    | .proj S i x => do (← σ x).field? S i
    | .fvar f as => do applyN (← σ f) (← Env.args σ as) n
    | .const c _ as => do
      let vs ← Env.args σ as
      applyN (← const c n) vs n

def const (c : Name) : Nat → Run Val
  | 0 => .timeout
  | n + 1 => do
    match ← Γ.decl c with
    | .defn ([], b) => eval b (fun _ => none) n
    | .defn f => return .clo (fun _ => none) f
    | d => construct d c []

/-- Application to one argument. A function runs when it receives its last parameter. -/
def apply (f a : Val) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match f with
    | .erased => return .erased
    | .clo σ ([p], b) => eval b (Env.set σ p a) n
    | .clo σ (p :: ps, b) => return .clo (Env.set σ p a) (ps, b)
    | .pap c as => do construct (← Γ.decl c) c (as ++ [a])
    | _ => .stuck

def applyN (f : Val) (as : List Val) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match as with
    | [] => return f
    | a :: as => do applyN (← apply f a n) as n
end

end LCNF.Pure

end OpSem
