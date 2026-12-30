import Lean.Expr
open Lean

namespace OpSem

/-- A constant as the compiler sees it. `erased` holds proofs. `neutral` holds
types and axioms.
`defn` holds the eta-expanded value that replaces the constant. `cases` holds each constructor with
its number of fields. `prim` holds a primitive constant with its implementation `run`. -/
inductive CDecl where
  | erased
  | neutral
  | defn (levelParams : List Name) (arity : Nat) (value : Expr)
  | ctor (numParams numFields : Nat)
  | cases (numParams numIndices : Nat) (alts : List (Name × Nat))
  | prim (arity : Nat) (run : List Expr → Option Expr)

def CDecl.arity : CDecl → Nat
  | .erased => 0
  | .neutral => 0
  | .defn _ n _ => n
  | .ctor np nf => np + nf
  | .cases np ni cs => np + 1 + ni + 1 + cs.length
  | .prim n _ => n

def CDecl.valueAt : CDecl → Nat → Bool
  | .neutral, _ => true
  | .ctor np nf, n => decide (n ≤ np + nf)
  | d, n => decide (n < d.arity)

@[simp] theorem CDecl.valueAt_erased : CDecl.erased.valueAt n = false := rfl
@[simp] theorem CDecl.valueAt_neutral : CDecl.neutral.valueAt n = true := rfl
@[simp] theorem CDecl.valueAt_defn : (CDecl.defn ps k v).valueAt n = decide (n < k) := rfl
@[simp] theorem CDecl.valueAt_ctor : (CDecl.ctor np nf).valueAt n = decide (n ≤ np + nf) := rfl
@[simp] theorem CDecl.valueAt_cases :
    (CDecl.cases np ni cs).valueAt n = decide (n < np + 1 + ni + 1 + cs.length) := rfl
@[simp] theorem CDecl.valueAt_prim : (CDecl.prim k run).valueAt n = decide (n < k) := rfl

def CDecl.strictAt : CDecl → Nat → Bool
  | .cases np ni _, i => i == np + 1 + ni
  | .neutral, _ => false
  | _, _ => true

end OpSem
