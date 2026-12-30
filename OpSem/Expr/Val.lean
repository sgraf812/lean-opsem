import Lean.Expr
open Lean

namespace OpSem

namespace Expr

/-- The values of the bound variables, by index, and of the free variables. -/
structure Env (V : Type) where
  bvars : List V := []
  fvars : FVarId → Option V := fun _ => none

def Env.push (ρ : Env V) (v : V) : Env V := { ρ with bvars := v :: ρ.bvars }

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo ρ b` is a function with the body `b`. -/
inductive Val where
  | erased
  | lit (l : Literal)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (ρ : Env Val) (body : Expr)

inductive Decl where
  | defn (body : Expr)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

def byteVal (b : UInt8) : Val :=
  .data ``UInt8.ofBitVec [.data ``BitVec.ofFin [.data ``Fin.mk [.lit (.natVal b.toNat), .erased]]]

/-- The constructor of `v` and its fields. -/
def asData : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.natVal 0) => some (``Nat.zero, [])
  | .lit (.natVal (n + 1)) => some (``Nat.succ, [.lit (.natVal n)])
  | .lit (.strVal s) => some (``String.ofByteArray, [.lit (.byteArrayVal s.toUTF8), .erased])
  | .lit (.byteArrayVal bs) => some (``ByteArray.mk, [.data ``Array.mk
      [bs.data.toList.foldr (fun b v => .data ``List.cons [byteVal b, v]) (.data ``List.nil [])]])
  | _ => none

/-- The constructor of `v` and its fields, for a case distinction on the constructors `ks`. -/
def view (ks : List (Name × Nat)) (v : Val) : Option (Name × List Val) :=
  match v, ks with
  | .erased, [(k, n)] => some (k, List.replicate n .erased)
  | v, _ => asData v

def field (i : Nat) : Val → Option Val
  | .erased => some .erased
  | v => do (← asData v).2[i]?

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


end Expr

end OpSem
