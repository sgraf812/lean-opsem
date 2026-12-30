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
@[grind] def eval (c : Code .pure) (σ : Env) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match c with
    | .let d k => do eval k (Env.set σ d.fvarId (← evalLet d.value σ n)) n
    | .fun d k | .jp d k => eval k (Env.set σ d.fvarId (.clo σ ⟨paramIds d.params, d.value⟩)) n
    | .jmp j as => do
      match ← σ j, ← Env.args σ as with
      | .clo σ' f, vs => if vs.length = f.params.length then eval f.body (Env.setN σ' f.params vs) n else .stuck
      | _, _ => .stuck
    | .cases c => do
      let (f, vs) ← selectAlt (Γ.ctors c.typeName) c.alts.toList (← σ c.discr)
      eval f.body (Env.setN σ f.params vs) n
    | .return x => σ x
    | .unreach _ => .stuck

@[grind] def evalLet (e : LetValue .pure) (σ : Env) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match e with
    | .erased => return .erased
    | .lit l => return .lit l
    | .proj S i x => do (← σ x).field? S i
    | .fvar f as => do (← Env.args σ as).foldlM (fun f a => apply f a n) (← σ f)
    | .const c _ as => do
      let vs ← Env.args σ as
      vs.foldlM (fun f a => apply f a n) (← const c n)

@[grind] def const (c : Name) : Nat → Run Val
  | 0 => .timeout
  | n + 1 => do
    match ← Γ.decls c with
    | .defn f => if f.params = [] then eval f.body (fun _ => none) n else return .clo (fun _ => none) f
    | d => d.mkConstApp? c []

/-- Application to one argument. A function runs when it receives its last parameter. -/
@[grind] def apply (f a : Val) : Nat → Run Val
  | 0 => .timeout
  | n + 1 =>
    match f with
    | .erased => return .erased
    | .clo σ f => match f.params with
      | [] => .stuck
      | [p] => eval f.body (Env.set σ p a) n
      | p :: ps => return .clo (Env.set σ p a) ⟨ps, f.body⟩
    | .pap c as => do (← Γ.decls c).mkConstApp? c (as ++ [a])
    | _ => .stuck
end

end LCNF.Pure

end OpSem
