import Lean
open Lean Meta Lean.Compiler.LCNF

namespace Design

/-! ## Runs -/

/-- The outcome of a run. -/
inductive Run (α : Type) where
  | timeout
  | stuck
  | ok (a : α)

namespace Run

protected def bind : Run α → (α → Run β) → Run β
  | timeout, _ => timeout
  | stuck, _ => stuck
  | ok a, f => f a

instance : Monad Run where
  pure := ok
  bind := Run.bind

instance : Coe (Option α) (Run α) where
  coe | some a => ok a | none => stuck

instance : MonadLift Option Run where
  monadLift x := x

end Run


/-! ## Core `Expr` -/

namespace Expr

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo bs ρ b` is a function with the body `b`. The list `bs`
gives the values of the bound variables, and `ρ` gives those of the free variables. -/
inductive Val where
  | erased
  | lit (l : Literal)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (bvars : List Val) (fvars : FVarId → Option Val) (body : Expr)

inductive Decl where
  | defn (body : Expr)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

/-- The constructor of `v` and its fields, for a case distinction on the constructors `ks`. -/
def view (ks : List (Name × Nat)) : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.natVal 0) => some (``Nat.zero, [])
  | .lit (.natVal (n + 1)) => some (``Nat.succ, [.lit (.natVal n)])
  | .lit (.strVal s) => some (``String.ofByteArray, [.lit (.byteArrayVal s.toUTF8), .erased])
  | .erased => match ks with
    | [(k, n)] => some (k, List.replicate n .erased)
    | _ => none
  | _ => none

def field (i : Nat) : Val → Option Val
  | .erased => some .erased
  | .data _ vs => vs[i]?
  | _ => none

/-- The constructor or primitive `c`, applied to `args`. -/
def construct (d : Decl) (c : Name) (args : List Val) : Option Val :=
  match d with
  | .defn _ => none
  | .ctor np nf => if args.length < np + nf then some (.pap c args)
    else if args.length = np + nf then some (.data c (args.drop np)) else none
  | .prim n run => if args.length < n then some (.pap c args)
    else if args.length = n then run args else none

/-- An eliminator: the discriminant is argument `major`, and the minor premises start at argument
`minors`. `ctors` lists the constructors with their numbers of fields. -/
structure Elim where
  arity : Nat
  major : Nat
  minors : Nat
  ctors : List (Name × Nat)

structure Decls where
  decl : Name → Option Decl
  elim : Name → Option Elim

/-- `e` as an eliminator with all its arguments: discriminant, constructors, minor premises. -/
def Decls.elimApp? (Δ : Decls) (e : Expr) : Option (Expr × List (Name × Nat) × List Expr) := do
  let .const c _ := e.getAppFn | none
  let r ← Δ.elim c
  let args := e.getAppArgs.toList
  guard (args.length = r.arity)
  return (← args[r.major]?, r.ctors, (args.drop r.minors).take r.ctors.length)

variable (Δ : Decls)

mutual
def eval (fuel : Nat) (bs : List Val) (ρ : FVarId → Option Val) (e : Expr) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match Δ.elimApp? e with
  | some (major, ks, minors) => do
    let (k, vs) ← view ks (← eval n bs ρ major)
    let minor ← minors[← (ks.map (·.1)).idxOf? k]?
    applyN n (← eval n bs ρ minor) vs
  | none => match e with
    | .bvar i => bs[i]?
    | .fvar x => ρ x
    | .lit l => return .lit l
    | .lam _ _ b _ => return .clo bs ρ b
    | .sort _ | .forallE .. | .mvar _ => return .erased
    | .mdata _ e => eval n bs ρ e
    | .letE _ _ e b _ => do eval n ((← eval n bs ρ e) :: bs) ρ b
    | .proj _ i s => do field i (← eval n bs ρ s)
    | .const c _ => do
      match ← Δ.decl c with
      | .defn b => eval n [] (fun _ => none) b
      | d => construct d c []
    | .app f a => do apply n (← eval n bs ρ f) (← eval n bs ρ a)

def apply (fuel : Nat) (f a : Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match f with
  | .erased => return .erased
  | .clo bs ρ b => eval n (a :: bs) ρ b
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

/-! ## Pure LCNF -/

namespace LCNF.Pure

deriving instance DecidableEq for FVarId

/-- The parameters and the code of a function. -/
abbrev Fn := List FVarId × Code .pure

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo σ b` is a function with the body `b`. -/
inductive Val where
  | erased
  | lit (l : LitValue)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (env : FVarId → Option Val) (body : Fn)

abbrev Env := FVarId → Option Val

inductive Decl where
  | defn (body : Fn)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

/-- The constructor of `v` and its fields, for a case distinction on the constructors `ks`. -/
def view (ks : List (Name × Nat)) : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.nat 0) => some (``Nat.zero, [])
  | .lit (.nat (n + 1)) => some (``Nat.succ, [.lit (.nat n)])
  | .lit (.str s) => some (``String.ofByteArray, [.lit (.byteArray s.toUTF8), .erased])
  | .erased => match ks with
    | [(k, n)] => some (k, List.replicate n .erased)
    | _ => none
  | _ => none

def field (i : Nat) : Val → Option Val
  | .erased => some .erased
  | .data _ vs => vs[i]?
  | _ => none

/-- The constructor or primitive `c`, applied to `args`. -/
def construct (d : Decl) (c : Name) (args : List Val) : Option Val :=
  match d with
  | .defn _ => none
  | .ctor np nf => if args.length < np + nf then some (.pap c args)
    else if args.length = np + nf then some (.data c (args.drop np)) else none
  | .prim n run => if args.length < n then some (.pap c args)
    else if args.length = n then run args else none

abbrev Decls := Name → Option Decl

def Env.set (σ : Env) (x : FVarId) (v : Val) : Env := fun y => if y = x then some v else σ y

def Env.bind (σ : Env) : List FVarId → List Val → Env
  | x :: xs, v :: vs => Env.bind (Env.set σ x v) xs vs
  | _, _ => σ

def Env.arg (σ : Env) : Arg .pure → Option Val
  | .erased | .type _ => some .erased
  | .fvar x => σ x

def Env.args (σ : Env) (as : Array (Arg .pure)) : Option (List Val) := as.toList.mapM (Env.arg σ)

def paramIds (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

def altCtors (alts : List (Alt .pure)) : List (Name × Nat) :=
  alts.filterMap fun | .alt k ps _ _ => some (k, ps.size) | _ => none

/-- The alternative for the constructor `k`: its parameters and its code. -/
def altFor (k : Name) : List (Alt .pure) → Option Fn
  | [] => none
  | .alt k' ps c _ :: as => if k = k' then some (paramIds ps, c) else altFor k as
  | .default c :: _ => some ([], c)

variable (Γ : Decls)

mutual
def eval (fuel : Nat) (σ : Env) (c : Code .pure) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match c with
  | .let d k => do eval n (Env.set σ d.fvarId (← evalLet n σ d.value)) k
  | .fun (.mk f _ ps _ b) k | .jp (.mk f _ ps _ b) k => eval n (Env.set σ f (.clo σ (paramIds ps, b))) k
  | .jmp j as => do
    let .clo σ' (ps, b) ← σ j | .stuck
    let vs ← Env.args σ as
    if vs.length = ps.length then eval n (Env.bind σ' ps vs) b else .stuck
  | .cases (.mk _ _ x alts) => do
    let (k, vs) ← view (altCtors alts.toList) (← σ x)
    let (ps, b) ← altFor k alts.toList
    eval n (Env.bind σ ps vs) b
  | .return x => σ x
  | .unreach _ => .stuck

def evalLet (fuel : Nat) (σ : Env) (e : LetValue .pure) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match e with
  | .erased => return .erased
  | .lit l => return .lit l
  | .proj _ i x => do field i (← σ x)
  | .fvar f as => do applyN n (← σ f) (← Env.args σ as)
  | .const c _ as => do applyN n (← const n c) (← Env.args σ as)

def const (fuel : Nat) (c : Name) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  do match ← Γ c with
  | .defn ([], b) => eval n (fun _ => none) b
  | .defn f => return .clo (fun _ => none) f
  | d => construct d c []

/-- Application to one argument. A function runs when it receives its last parameter. -/
def apply (fuel : Nat) (f a : Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match f with
  | .erased => return .erased
  | .clo σ ([p], b) => eval n (Env.set σ p a) b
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

/-! ## The pass `toLCNF` -/

namespace ToLCNF

def litValue : Literal → LitValue
  | .natVal n => .nat n
  | .strVal s => .str s
  | .byteArrayVal b => .byteArray b

/-- `Agree v w`: `v` and `w` are the same data. Functions agree with all functions. -/
inductive Agree : Expr.Val → LCNF.Pure.Val → Prop where
  | erased : Agree .erased .erased
  | lit : Agree (.lit l) (.lit (litValue l))
  | data : (h : vs.length = ws.length) → (∀ (i : Nat) (_ : i < vs.length), Agree vs[i] ws[i]) →
      Agree (.data k vs) (.data k ws)
  | fn : v matches .clo .. | .pap .. → w matches .clo .. | .pap .. → Agree v w

/-- No run of the program `c` is stuck. -/
def _root_.Design.Expr.Safe (Δ : Expr.Decls) (c : Name) : Prop :=
  ∀ n, Expr.eval Δ n [] (fun _ => none) (.const c []) ≠ .stuck

/-- The LCNF program `c` in `Γ` refines the program `c` in `Δ`. -/
def Refines (Δ : Expr.Decls) (Γ : LCNF.Pure.Decls) (c : Name) : Prop :=
  Expr.Safe Δ c ∧ ∀ n v, Expr.eval Δ n [] (fun _ => none) (.const c []) = .ok v →
    ∃ m w, LCNF.Pure.const Γ m c = .ok w ∧ Agree v w

end ToLCNF

end Design
