import OpSem.Syntax.CDecl
open Lean

namespace OpSem.Examples

def c (n : Name) : Expr := .const n []
def lam (b : Expr) : Expr := .lam `x (.sort 0) b .default
def nat (n : Nat) : Expr := .lit (.natVal n)
def show? (e : Option Expr) : String := match e with
  | some (.mvar ⟨.anonymous⟩) => "◾"
  | some e => toString e
  | none => "none"

def Δex : Name → Option CDecl
  | `id => some (.defn [] 1 (lam (.bvar 0)))
  | `K => some (.defn [] 2 (lam (lam (.bvar 1))))
  | `loop => some (.defn [] 0 (c `loop))
  | `Z => some (.ctor 0 0)
  | `S => some (.ctor 0 1)
  | `N.casesOn => some (.cases 0 0 [(`Z, 0), (`S, 1)])
  | `double => some (.defn [] 1 (lam (mkAppN (c `N.casesOn)
      #[.sort 0, .bvar 0, c `Z, lam (.app (c `S) (.app (c `S) (.app (c `double) (.bvar 0))))])))
  | `F => some (.ctor 0 0)
  | `T => some (.ctor 0 0)
  | `B.casesOn => some (.cases 0 0 [(`F, 0), (`T, 0)])
  | `Pair.mk => some (.ctor 2 2)
  | `T3 => some (.ctor 0 3)
  | `rot => some (.defn [] 3 (lam (lam (lam (mkAppN (c `T3) #[.bvar 0, .bvar 2, .bvar 1])))))
  | `thm => some .erased
  | `SortOf => some (.defn [`u] 0 (.sort (.param `u)))
  | `And.intro => some (.ctor 2 2)
  | `And.casesOn => some (.cases 2 0 [(`And.intro, 2)])
  | `Nat.add => some (.prim 2 fun
      | [.lit (.natVal a), .lit (.natVal b)] => some (nat (a + b))
      | _ => none)
  | _ => none

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def len : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1

partial def count (n : Nat) : Nat := if n = 0 then 0 else count (n - 1) + 1

partial def loop (u : Unit) : Bool := loop u
@[macro_inline] def myand (x y : Bool) : Bool := match x with | false => false | true => y
@[noinline] def mk (_ : Unit) : List (Bool → Bool) := [myand false]
def tst0 (u : Unit) : Bool := myand false (loop u)
@[noinline] def escC (_ : Unit) : List (Bool → Bool → Bool) := [@Bool.casesOn (fun _ => Bool) true]
def sel (b : Bool) (f g : Nat → Nat) : Nat → Nat := match b with | true => f | false => g

theorem foo : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩
def usesProj (n : Nat) : Nat := have _h : 1 = 1 := foo.1; n + 1
def usesRec (n : Nat) : Nat := have _h : 0 + n = n := Nat.rec rfl (fun _ ih => congrArg Nat.succ ih) n; n
def usesHyp (p : Nat × Nat) (h : p.1 = 1 ∧ True) : Nat := have _h : p.1 = 1 := h.1; p.2
theorem bar : (1, 5).1 = 1 ∧ True := ⟨rfl, trivial⟩
inductive T | a | b
def useT (t : T) (n : Nat) : Nat := have _h : t = t := T.rec (motive := fun t => t = t) rfl rfl t; n

inductive Tree (α : Type) | leaf | node (l : Tree α) (x : α) (r : Tree α)
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (x : α) (v : Vec α n) : Vec α (n + 1)
inductive Rose | mk (children : List Rose)
mutual
inductive Even' | zero | succ (o : Odd')
inductive Odd' | succ (e : Even')
end
structure Both (p q : Prop) : Prop where
  left : p
  right : q

opaque A : Type := Nat
noncomputable def chosen : Type := Classical.choice ⟨Nat⟩
def passType (n : Nat) : Nat := (fun (_ : Type) (n : Nat) => n) chosen n

inductive N where | z | s (n : N)
inductive Col where | r | g
inductive Bx where | mk (α : Type) (x : α) (h : 1 = 1)
axiom badN : N.z = N.s N.z
axiom badCol : Col.r = Col.g
axiom badNat : Nat.zero = Nat.succ Nat.zero

def applyTo0 {α : Sort u} (f : Nat → α) : Nat := let _x := f 0; 5
def applyToStuck {α : Sort u} (f : Nat → α) : Nat := let _x := f (N.noConfusion badN); 5
theorem zeroEq (_ : Nat) : 0 = 0 := rfl

end OpSem.Examples
