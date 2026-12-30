import Lean.Compiler.LCNF.Basic
open Lean Lean.Compiler.LCNF

namespace OpSem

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

def byteVal (b : UInt8) : Val :=
  .data ``UInt8.ofBitVec [.data ``BitVec.ofFin [.data ``Fin.mk [.lit (.nat b.toNat), .erased]]]

/-- The constructor of `v` and its fields. -/
def asData : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.nat 0) => some (``Nat.zero, [])
  | .lit (.nat (n + 1)) => some (``Nat.succ, [.lit (.nat n)])
  | .lit (.str s) => some (``String.ofByteArray, [.lit (.byteArray s.toUTF8), .erased])
  | .lit (.byteArray bs) => some (``ByteArray.mk, [.data ``Array.mk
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

/-- `ctors T` lists the constructors of the type `T` with their numbers of fields. -/
structure Decls where
  decl : Name → Option Decl
  ctors : Name → List (Name × Nat)

def Env.set (σ : Env) (x : FVarId) (v : Val) : Env := fun y => if y = x then some v else σ y

def Env.bind (σ : Env) : List FVarId → List Val → Env
  | x :: xs, v :: vs => Env.bind (Env.set σ x v) xs vs
  | _, _ => σ

def Env.arg (σ : Env) : Arg .pure → Option Val
  | .erased | .type _ => some .erased
  | .fvar x => σ x

def Env.args (σ : Env) (as : Array (Arg .pure)) : Option (List Val) := as.toList.mapM (Env.arg σ)

def paramIds (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

/-- The alternative for the constructor `k`: its parameters and its code. -/
def altFor (k : Name) : List (Alt .pure) → Option Fn
  | [] => none
  | .alt k' ps c _ :: as => if k = k' then some (paramIds ps, c) else altFor k as
  | .default c :: _ => some ([], c)

end LCNF.Pure

end OpSem
