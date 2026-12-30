module

public import Lean.Expr
import all Lean.Expr

open Lean

@[expose] public section

namespace OpSem

namespace Expr

/-- The values of the bound variables, by index, and of the free variables. -/
structure Env (V : Type) where
  bvars : List V := []
  fvars : FVarId → Option V := fun _ => none

def Env.push (ρ : Env V) (v : V) : Env V := { ρ with bvars := v :: ρ.bvars }

/-- Binds the variables of nested lambdas to `vs`, where the outermost lambda binds the first value. -/
def Env.pushN (ρ : Env V) (vs : List V) : Env V := { ρ with bvars := vs.reverse ++ ρ.bvars }

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo ρ b` is the value of `fun x => b` in the environment `ρ`: in the open term `b`, index
`0` is the argument, and index `i + 1` is index `i` of `ρ`. -/
inductive Val where
  | erased
  | lit (l : Literal)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (ρ : Env Val) (body : Expr)

/-- Types are erased, so universe levels do not affect evaluation. A declaration has no universe
parameters, and the levels of a constant are ignored. -/
inductive Decl where
  | defn (body : Expr)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

def Val.ofByte (b : UInt8) : Val :=
  .data ``UInt8.ofBitVec [.data ``BitVec.ofFin [.data ``Fin.mk [.lit (.natVal b.toNat), .erased]]]

/-- The constructor of `v` and its fields, where a literal is a constructor application. -/
def Val.toCtor? : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.natVal 0) => some (``Nat.zero, [])
  | .lit (.natVal (n + 1)) => some (``Nat.succ, [.lit (.natVal n)])
  | .lit (.strVal s) => some (``String.ofByteArray, [.lit (.byteArrayVal s.toUTF8), .erased])
  | .lit (.byteArrayVal bs) => some (``ByteArray.mk, [.data ``Array.mk
      [bs.data.toList.foldr (fun b v => .data ``List.cons [.ofByte b, v]) (.data ``List.nil [])]])
  | _ => none

/-- Field `i` of `v` as a value of the structure `S`. The name of a constructor starts with the name
of its type. -/
def Val.field? (S : Name) (i : Nat) : Val → Option Val
  | .erased => some .erased
  | v => do
    let (k, vs) ← v.toCtor?
    if k.getPrefix = S then vs[i]? else none

/-- The value of the constant `c` applied to `args`, where `d` declares `c` as a constructor or a
primitive. With too few arguments, it is a partial application. -/
def Decl.mkConstApp? (d : Decl) (c : Name) (args : List Val) : Option Val :=
  match d with
  | .defn _ => none
  | .ctor np nf => if args.length < np + nf then some (.pap c args)
    else if args.length = np + nf then some (.data c (args.drop np)) else none
  | .prim n run => if args.length < n then some (.pap c args)
    else if args.length = n then run args else none

@[simp, grind =] theorem Decl.mkConstApp?_defn : (Decl.defn b).mkConstApp? c args = none := rfl

/-- An alternative of an eliminator. `body` is below `numFields` lambdas. -/
structure Alt where
  ctor : Name
  numFields : Nat
  body : Expr

/-- The body of the alternative for `v`, and the values of its fields. An erased value has the
only constructor of its type. -/
def selectAlt (alts : List Alt) : Val → Option (Expr × List Val)
  | .erased => match alts with
    | [a] => some (a.body, List.replicate a.numFields .erased)
    | _ => none -- no large sum elimination for erased values
  | v => do
    let (k, vs) ← v.toCtor?
    let a ← alts.find? (·.ctor = k)
    if vs.length = a.numFields then some (a.body, vs) else none

/-- An eliminator: the discriminant is argument `major`, and the minor premises start at argument
`minors`. `ctors` lists the constructors with their numbers of fields. -/
structure Elim where
  arity : Nat
  major : Nat
  minors : Nat
  ctors : List (Name × Nat)

structure Decls where
  decls : Name → Option Decl
  elims : Name → Option Elim

/-- The body of `n` nested lambdas. -/
def lamBody? : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .lam _ _ b _ => lamBody? n b
  | _, _ => none

/-- `e` as an eliminator with all its arguments: the discriminant and the alternatives. -/
def Decls.elimApp? (Δ : Decls) (e : Expr) : Option (Expr × List Alt) := do
  let .const c _ := e.getAppFn | none
  let r ← Δ.elims c
  let args := e.getAppArgs.toList
  if args.length = r.arity then
    let alts ← (r.ctors.zip (args.drop r.minors)).mapM fun ((k, n), m) => return ⟨k, n, ← lamBody? n m⟩
    return (← args[r.major]?, alts)
  else none

section
variable {Δ : Decls}

theorem Decls.elimApp?_eq_none {e : Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) : Δ.elimApp? e = none := by
  unfold Decls.elimApp?
  split
  · exact absurd ‹_› (h _ _)
  · rfl

local macro "no_elim" : tactic => `(tactic| exact Decls.elimApp?_eq_none (by intro _ _; simp [Lean.Expr.getAppFn]))

@[grind =] theorem elimApp?_bvar : Δ.elimApp? (.bvar i) = none := by no_elim
@[grind =] theorem elimApp?_fvar : Δ.elimApp? (.fvar x) = none := by no_elim
@[grind =] theorem elimApp?_lit : Δ.elimApp? (.lit l) = none := by no_elim
@[grind =] theorem elimApp?_lam : Δ.elimApp? (.lam x t b bi) = none := by no_elim
@[grind =] theorem elimApp?_sort : Δ.elimApp? (.sort u) = none := by no_elim
@[grind =] theorem elimApp?_forallE : Δ.elimApp? (.forallE x t b bi) = none := by no_elim
@[grind =] theorem elimApp?_mvar : Δ.elimApp? (.mvar m) = none := by no_elim
@[grind =] theorem elimApp?_mdata : Δ.elimApp? (.mdata m e) = none := by no_elim
@[grind =] theorem elimApp?_letE : Δ.elimApp? (.letE x t e b nd) = none := by no_elim
@[grind =] theorem elimApp?_proj : Δ.elimApp? (.proj S i e) = none := by no_elim
@[grind =] theorem elimApp?_const : Δ.elimApp? (.const c us) = none := by
  have : (Expr.const c us).getAppArgs.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList]
    rfl
  simp only [Decls.elimApp?, Lean.Expr.getAppFn, this]
  cases Δ.elims c <;> simp

end

end Expr

end OpSem
