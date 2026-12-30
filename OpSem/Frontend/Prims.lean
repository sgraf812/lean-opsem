import OpSem.Erasure.Check
open Lean

namespace OpSem

def mkNat (n : Nat) : Expr := .lit (.natVal n)
def mkBool (b : Bool) : Expr := .const (if b then ``Bool.true else ``Bool.false) []
def mkDec (b : Bool) : Expr :=
  mkAppN (.const (if b then ``Decidable.isTrue else ``Decidable.isFalse) []) #[erased, erased]

def natOp (f : Nat → Nat → Expr) : List Expr → Option Expr :=
  litOp fun
    | [.natVal a, .natVal b] => some (f a b)
    | _ => none

def prims : List (Name × CDecl) :=
  [(``lcUnreachable, .prim 0 fun _ => none),
   (``Nat.zero, .prim 0 (litOp fun _ => some (mkNat 0))),
   (``Nat.succ, .prim 1 (litOp fun | [.natVal a] => some (mkNat (a + 1)) | _ => none)),
   (``Nat.add, .prim 2 (natOp fun a b => mkNat (a + b))),
   (``Nat.sub, .prim 2 (natOp fun a b => mkNat (a - b))),
   (``Nat.mul, .prim 2 (natOp fun a b => mkNat (a * b))),
   (``Nat.div, .prim 2 (natOp fun a b => mkNat (a / b))),
   (``Nat.mod, .prim 2 (natOp fun a b => mkNat (a % b))),
   (``Nat.pow, .prim 2 (natOp fun a b => mkNat (a ^ b))),
   (``Nat.beq, .prim 2 (natOp fun a b => mkBool (a.beq b))),
   (``Nat.ble, .prim 2 (natOp fun a b => mkBool (a.ble b))),
   (``Nat.decEq, .prim 2 (natOp fun a b => mkDec (a.beq b))),
   (``Nat.decLt, .prim 2 (natOp fun a b => mkDec (a.blt b))),
   (``Nat.decLe, .prim 2 (natOp fun a b => mkDec (a.ble b))),
   (``String.append, .prim 2 (litOp fun
     | [.strVal a, .strVal b] => some (.lit (.strVal (a ++ b)))
     | _ => none)),
   (``String.length, .prim 1 (litOp fun
     | [.strVal a] => some (mkNat a.length)
     | _ => none))]

theorem prims_ok : ∀ p ∈ prims, p.2.PrimOK := by
  simp [prims, CDecl.PrimOK, natOp, litOp_er, PrimEr.none]

def primCtors : List Name :=
  [``Bool.true, ``Bool.false, ``Decidable.isTrue, ``Decidable.isFalse]

end OpSem
