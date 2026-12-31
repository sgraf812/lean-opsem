module

public import Lean.Compiler.LCNF.Basic

open Lean Lean.Compiler.LCNF

@[expose] public section

namespace OpSem

namespace LCNF.Pure

deriving instance DecidableEq for FVarId

/-- The parameters and the code of a function. -/
structure Fn where
  params : List FVarId
  body : Code .pure

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo σ f` is the value of the function `f` in the environment `σ`, which does not bind
the parameters of `f`. -/
inductive Val where
  | erased
  | lit (l : LitValue)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (σ : FVarId → Option Val) (f : Fn)

abbrev Env := FVarId → Option Val

inductive Decl where
  | defn (f : Fn)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

def Val.ofByte (b : UInt8) : Val :=
  .data ``UInt8.ofBitVec [.data ``BitVec.ofFin [.data ``Fin.mk [.lit (.nat b.toNat), .erased]]]

/-- The constructor of `v` and its fields, where a literal is a constructor application. -/
def Val.toCtor? : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.nat 0) => some (``Nat.zero, [])
  | .lit (.nat (n + 1)) => some (``Nat.succ, [.lit (.nat n)])
  | .lit (.str s) => some (``String.ofByteArray, [.lit (.byteArray s.toUTF8), .erased])
  | .lit (.byteArray bs) => some (``ByteArray.mk, [.data ``Array.mk
      [bs.data.toList.foldr (fun b v => .data ``List.cons [.ofByte b, v]) (.data ``List.nil [])]])
  | _ => none

/-- Field `i` of `v`, where `k` is the only constructor of the type of `v`. -/
def Val.field? (k : Name) (i : Nat) : Val → Option Val
  | .erased => some .erased
  | v => do
    let (k', vs) ← v.toCtor?
    if k' = k then vs[i]? else none

/-- The value of the constant `c` applied to `args`, where `d` declares `c` as a constructor or a
primitive. With too few arguments, it is a partial application. -/
def Decl.mkConstApp? (d : Decl) (c : Name) (args : List Val) : Option Val :=
  match d with
  | .defn _ => none
  | .ctor np nf => if args.length < np + nf then some (.pap c args)
    else if args.length = np + nf then some (.data c (args.drop np)) else none
  | .prim n run => if args.length < n then some (.pap c args)
    else if args.length = n then run args else none

@[simp, grind =] theorem Decl.mkConstApp?_defn : (Decl.defn f).mkConstApp? c args = none := rfl

/-- `ctors T` lists the constructors of the type `T` with their numbers of fields, and `structCtor`
maps a structure to its constructor. -/
structure Decls where
  decls : Name → Option Decl
  ctors : Name → List (Name × Nat)
  structCtor : Name → Option Name

def Env.set (σ : Env) (x : FVarId) (v : Val) : Env := fun y => if y = x then some v else σ y

def Env.setN (σ : Env) : List FVarId → List Val → Env
  | x :: xs, v :: vs => Env.setN (Env.set σ x v) xs vs
  | _, _ => σ

def Env.arg (σ : Env) : Arg .pure → Option Val
  | .erased | .type _ => some .erased
  | .fvar x => σ x

def Env.args (σ : Env) (as : Array (Arg .pure)) : Option (List Val) := as.toList.mapM (Env.arg σ)

def paramIds (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

/-- The alternative for the constructor `k`: its parameters and its code. The default alternative
applies if `k` has no alternative. -/
def findAlt (k : Name) (alts : List (Alt .pure)) : Option Fn :=
  alts.findSome? (fun | .alt k' ps c _ => if k = k' then some ⟨paramIds ps, c⟩ else none | _ => none) <|>
  alts.findSome? (fun | .default c => some ⟨[], c⟩ | _ => none)

/-- The alternative for `v`, and the values of its fields. An erased value has the only constructor
of its type, which has the constructors `ctors`. -/
def selectAlt (ctors : List (Name × Nat)) (alts : List (Alt .pure)) (v : Val) : Option (Fn × List Val) := do
  let (k, vs) ← match v, ctors with
    | .erased, [(k, n)] => some (k, List.replicate n .erased)
    | v, _ => v.toCtor?
  return (← findAlt k alts, vs)

end LCNF.Pure

end OpSem
