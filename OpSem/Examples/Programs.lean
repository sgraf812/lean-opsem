import OpSem.Frontend.Command
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

namespace Examples

example : Expr.apply Δ .erased a (n + 1) = .ok .erased := rfl
example : Expr.apply Δ (.lit (.natVal 3)) a (n + 1) = .stuck := rfl

inductive Col3 | r | g | b
partial def spin (n : Nat) : Nat := spin (n + 1)
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
def t1 := fib 10
/-- info: 55 -/
#guard_msgs in
#opsem_eval t1
def sel (b : Bool) (f g : Nat → Nat) : Nat → Nat := match b with | true => f | false => g
def t2 := sel true (· + 1) (fun _ => 0) 3
/-- info: 4 -/
#guard_msgs in
#opsem_eval t2
def add3 (a b c : Nat) := a + b + c
def t3 := ([1, 2].map (add3 10 20)).foldl (· + ·) 0
/-- info: 63 -/
#guard_msgs in
#opsem_eval t3
def usesHyp (p : Nat × Nat) (_ : p.1 = 1 ∧ True) : Nat := p.2
def t4 := usesHyp (1, 5) ⟨rfl, trivial⟩
/-- info: 5 -/
#guard_msgs in
#opsem_eval t4
def jn (b : Bool) (n : Nat) : Nat := let x := if b then n + 1 else n * 2; x + x
def t5 := jn false 4
/-- info: 16 -/
#guard_msgs in
#opsem_eval t5
partial def count (n : Nat) : Nat := if n = 0 then 0 else count (n - 1) + 1
def t6 := count 5
/-- info: 5 -/
#guard_msgs in
#opsem_eval t6
def pick (c : Col3) : Nat := match c with | .r => spin 0 | _ => 3
def t7 := pick .g
/-- info: 3 -/
#guard_msgs in
#opsem_eval t7
theorem two (n : Nat) : n = n := rfl
theorem exx : ∃ n : Nat, n = 1 := ⟨1, rfl⟩
def useP (n : Nat) (_ : ∃ k : Nat, k = k) : Nat := n
def t8 := useP 3 ⟨_, two (Classical.choose exx)⟩
/-- info: 3 -/
#guard_msgs in
#opsem_eval t8
initialize seven : Nat ← pure 7
def t9 := seven
/-- info: stuck; the program mentions constants without a model: OpSem.Examples.seven -/
#guard_msgs in
#opsem_eval t9
inductive N where | z | s (n : N)
def t10 : Nat := N.noConfusion (rfl : N.s .z = N.s .z) (fun _ => 7)
/-- info: 7 -/
#guard_msgs in
#opsem_eval t10
def t11 : Nat := @Nat.noConfusion Nat 3 3 rfl (fun _ => 7)
/-- info: 7 -/
#guard_msgs in
#opsem_eval t11
def t12 : Nat := Col3.noConfusion (rfl : Col3.r = Col3.r) 7
/-- info: 7 -/
#guard_msgs in
#opsem_eval t12
def t13 := Quot.lift (fun n : Nat => n + 1) (fun _ _ h => congrArg (· + 1) h) (Quot.mk (fun (a b : Nat) => a = b) 3)
/-- info: 4 -/
#guard_msgs in
#opsem_eval t13
def t14 := (cast (rfl : Nat = Nat) 5)
/-- info: 5 -/
#guard_msgs in
#opsem_eval t14
def t15 := Id.run do
  let mut s := 0
  for i in [1, 2, 3] do s := s + i
  return s
/-- info: 6 -/
#guard_msgs in
#opsem_eval t15
def esc : List (Bool → Bool → Bool) := [@Bool.casesOn (fun _ => Bool) true]
def t16 := match esc with | f :: _ => f false true | [] => false
/-- info: Bool.true -/
#guard_msgs in
#opsem_eval t16
def h.{u} {α : Sort u} (_ : α) (b : Bool) : Nat := match b with | true => 1 | false => 2
def t17 := h trivial true
/-- info: 1 -/
#guard_msgs in
#opsem_eval t17
def pu (x : PUnit.{0}) : Nat := match x with | .unit => 3
def t18 := pu ⟨⟩
/-- info: 3 -/
#guard_msgs in
#opsem_eval t18
def t19 := (⟨5, by decide⟩ : {n : Nat // n < 6}).val + (3, 4).2
/-- info: 9 -/
#guard_msgs in
#opsem_eval t19
mutual
def ev : Nat → Bool | 0 => true | n+1 => od n
def od : Nat → Bool | 0 => false | n+1 => ev n
end
def t20 := ev 5
/-- info: Bool.false -/
#guard_msgs in
#opsem_eval t20

def u1 : Nat := String.casesOn (motive := fun _ => Nat) "a" (fun _ _ => 42)
/-- info: 42 -/
#guard_msgs in
#opsem_eval u1
@[macro_inline] def mi (b : Bool) (n : Nat) : Nat := if b then n else 0
def mc (b : Bool) (n : Nat) : Nat := if b then n else 0
@[csimp] theorem mi_mc : @mi = @mc := rfl
def u2 := mi false 3 + mi true 4
/-- info: 4 -/
#guard_msgs in
#opsem_eval u2
def realAdd (a b : Nat) := a + b
@[implemented_by realAdd] axiom axAdd : Nat → Nat → Nat
def u3 := axAdd 2 3 + 1
/-- info: 6 -/
#guard_msgs in
#opsem_eval u3
def u4 := if Col3.r.ctorIdx = Col3.g.ctorIdx then 1 else 2
/-- info: 2 -/
#guard_msgs in
#opsem_eval u4
def u5 := b"AB"
/-- info: bytes [65, 66] -/
#guard_msgs in
#opsem_eval u5
opaque unknown : Nat → Nat → Nat
@[extern "nope"] opaque ext : Nat → Nat → Nat
def mkTy (_ : Nat) : Type := Nat
def u6 : Nat := let _t : Type := mkTy (ext 1 2); 42
/-- info: 42 -/
#guard_msgs in
#opsem_eval u6
def u7 : Nat := @Eq.rec Nat (ext 1 2) (fun _ _ => Nat) 42 (ext 1 2) rfl
/-- info: 42 -/
#guard_msgs in
#opsem_eval u7
@[noinline] def ignoreFn (_ : Nat → Nat) : Nat := 42
def u8 : Nat := let f : Nat → Nat := Bool.casesOn true (fun y => y) (let z := ext 1 2; fun y => z + y); ignoreFn f
/-- info: stuck; the program mentions constants without a model: OpSem.Examples.ext -/
#guard_msgs in
#opsem_eval u8
def dv := spin 0
/-- info: timeout -/
#guard_msgs in
#opsem_eval dv

def bytes1 : Nat := match b"AB" with | ⟨_⟩ => 3
/-- info: 3 -/
#guard_msgs in
#opsem_eval bytes1
elab "byteProj" : term => return .proj ``ByteArray 0 (.lit (.byteArrayVal "AB".toUTF8))
def bytes2 : Nat := match (byteProj : Array UInt8) with | ⟨[_, ⟨⟨n, _⟩⟩]⟩ => n | _ => 0
/-- info: 66 -/
#guard_msgs in
#opsem_eval bytes2
def sparseList (xs : List Nat) : Nat := match xs with | _ :: _ :: _ => 7 | _ => 0
def sparse1 := sparseList [1, 2] + 10 * sparseList [1]
/-- info: 7 -/
#guard_msgs in
#opsem_eval sparse1
def sparseEsc : List (Nat → Nat) := [fun n => match n with | 0 => 1 | 5 => 2 | _ => 3]
def sparse2 := match sparseEsc with | f :: _ => f 0 + 10 * f 5 + 100 * f 6 | _ => 0
/-- info: 321 -/
#guard_msgs in
#opsem_eval sparse2
inductive Term where | var (n : Nat) | app (f a : Term) | lam (b : Term)
def Term.size : Term → Nat | app f a => f.size + a.size | lam b => b.size + 1 | _ => 1
def sparse3 := match Term.app (.lam (.var 0)) (.var 3) with | .app (.lam _) a => a.size + 5 | _ => 0
/-- info: 6 -/
#guard_msgs in
#opsem_eval sparse3
elab "strProj" : term => return .proj ``String 0 (mkStrLit "a")
def bytes3 : ByteArray := strProj
/-- info: bytes [97] -/
#guard_msgs in
#opsem_eval bytes3
unsafe def erasedBool : Nat := match (unsafeCast True : Bool) with | true => 1 | _ => 2
/-- info: stuck -/
#guard_msgs in
#opsem_eval erasedBool

def minorVar (f : Nat → Nat → Nat) (p : Nat × Nat) : Nat := Prod.casesOn (motive := fun _ => Nat) p f
def minor1 := minorVar (· - ·) (7, 3)
/-- info: 4 -/
#guard_msgs in
#opsem_eval minor1
def minor2 (n : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat → Nat) n id Nat.add 5
def minor3 := minor2 0 + 10 * minor2 3
/-- info: 75 -/
#guard_msgs in
#opsem_eval minor3
def minorProof : Nat := (Nat.casesOn (motive := fun _ => {n : Nat // n = n}) 2 ⟨0, rfl⟩ fun n => ⟨n, rfl⟩).1
/-- info: 1 -/
#guard_msgs in
#opsem_eval minorProof

unsafe def castLit : Nat := (unsafeCast 5 : {n : Nat // n = n}).1
/-- info: stuck -/
#guard_msgs in
#opsem_eval castLit
unsafe def castPair : Nat := (unsafeCast (1, 2) : {n : Nat // n = n}).1
/-- info: stuck -/
#guard_msgs in
#opsem_eval castPair
def head := [4, 5, 6].head!
/-- info: 4 -/
#guard_msgs in
#opsem_eval head
def table : Array Nat := (List.range 300).toArray
def look (n : Nat) : Nat := if h : n < table.size then table[n] else 0
def look3 := look 3
/-- info: stuck; the program mentions constants without a model: Array.size, Array.mk, Array.getInternal -/
#guard_msgs in
#opsem_eval look3

structure Private where private mk ::
  x : Nat
  y : Nat
structure Dotted where a.b ::
  x : Nat
/-- info: 34 -/
#guard_msgs in
#opsem_eval let p : Private := ⟨3, 4⟩; 10 * p.x + p.y
/-- info: 7 -/
#guard_msgs in
#opsem_eval (Dotted.a.b 7).x

def userImpl._impl (n : Nat) := n + 4
@[implemented_by userImpl._impl] def userImpl (n : Nat) := n
def userOverride._override (n : Nat) := n + 5
@[implemented_by userOverride._override] def userOverride (n : Nat) := n
namespace Sibling
def _impl := 0
def g._override (n : Nat) := n + 1
@[implemented_by g._override] def g (n : Nat) := n
/-- info: 4 -/
#guard_msgs in
#opsem_eval g 3
end Sibling
inductive Sized where | leaf | node (a b : Sized)
with
  @[computed_field] size : Sized → Nat | .leaf => 1 | .node a b => a.size + b.size
/-- info: 7 -/
#guard_msgs in
#opsem_eval userImpl 3
/-- info: 8 -/
#guard_msgs in
#opsem_eval userOverride 3
/-- info: 2 -/
#guard_msgs in
#opsem_eval match Sized.node .leaf (.node .leaf .leaf) with | .node _ (.node ..) => 2 | _ => 1
/-- info: stuck; the program mentions constants without a model: OpSem.Examples.Sized.rec -/
#guard_msgs in
#opsem_eval Sized.leaf.size
def Sized.foo._override (_ : Sized) := 99
@[implemented_by Sized.foo._override] def Sized.foo (_ : Sized) := 1
/-- info: 99 -/
#guard_msgs in
#opsem_eval Sized.foo .leaf
inductive Doubled where | a (n : Nat) | b (n : Nat)
with
  @[computed_field] double : Doubled → Nat | .a n => n + n | .b n => n + 1
/-- info: 10 -/
#guard_msgs in
#opsem_eval (Doubled.a 5).double

/-- info: 5 -/
#guard_msgs in
#opsem_eval @Eq.ndrec Nat (spin 1) (fun _ => Nat) 5 (spin 1) rfl
/-- info: 5 -/
#guard_msgs in
#opsem_eval @Eq.recOn Nat (spin 1) (fun _ _ => Nat) (spin 1) rfl 5
/-- info: 5 -/
#guard_msgs in
#opsem_eval @HEq.ndrec Nat (spin 1) (fun _ => Nat) 5 Nat (spin 1) HEq.rfl
/-- info: 7 -/
#guard_msgs in
#opsem_eval And.rec (motive := fun _ => Nat → Nat) (fun _ _ x => x + 3) (And.intro trivial trivial) 4
@[noinline] def choose (b : Bool) (f : Unit → Nat) : Nat := if b then f () else 7
/-- info: timeout -/
#guard_msgs in
#opsem_eval @Eq.rec Nat 0 (fun _ _ => Nat → Nat) (fun x => choose false fun _ => x) 0 rfl (spin 0)
/-- info: timeout -/
#guard_msgs in
#opsem_eval And.rec (motive := fun _ => Nat → Nat) (fun _ _ x => choose false fun _ => x) (And.intro trivial trivial) (spin 0)
/-- info: timeout -/
#guard_msgs in
#opsem_eval @Nat.noConfusion (Nat → Nat) 1 1 rfl (fun _ x => choose false fun _ => x) (spin 0)
/-- info: 5 -/
#guard_msgs in
#opsem_eval @Nat.noConfusion Nat (Nat.succ (spin 1)) (Nat.succ (spin 1)) rfl (fun _ => 5)
inductive Fields where | mk (n : Nat) (h : n = n) (m : Nat) | none
/-- info: 5 -/
#guard_msgs in
#opsem_eval @Fields.noConfusion Nat (.mk 1 rfl 2) (.mk 1 rfl 2) rfl (fun _ _ => 5)
/-- info: 5 -/
#guard_msgs in
#opsem_eval @Fields.mk.noConfusion Nat 1 rfl 2 1 rfl 2 rfl (fun _ _ => 5)
noncomputable def varSides (m n : Nat) (h : m = n) := @Nat.noConfusion Nat m n h
/-- info: 5 -/
#guard_msgs in
#opsem_eval let _f := varSides; 5
@[noinline] def ignore {α : Type} (_ : α) : Nat := 42
/-- info: 42 -/
#guard_msgs in
#opsem_eval ignore (Prod.mk (β := Nat) (spin 1))
/-- info: 42 -/
#guard_msgs in
#opsem_eval ignore (@Empty.rec (fun _ => Nat))
/-- info: stuck -/
#guard_msgs in
#opsem_eval lcUnreachable (α := Nat)
structure Indexed (n : Nat) where w : Nat
/-- info: 42 -/
#guard_msgs in
#opsem_eval ignore fun x : Indexed (spin 0) => @Indexed.w (spin 0) x
/-- info: timeout -/
#guard_msgs in
#opsem_eval (Indexed.mk 3 : Indexed (spin 0)).w

inductive Ten | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
def nestedDefaults (x0 x1 x2 x3 x4 x5 : Ten) : Nat :=
  match x0 with
  | .c0 => 0
  | _ => match x1 with
  | .c0 => 1
  | _ => match x2 with
  | .c0 => 2
  | _ => match x3 with
  | .c0 => 3
  | _ => match x4 with
  | .c0 => 4
  | _ => match x5 with
  | .c0 => 5
  | _ => 6
/-- info: 6 -/
#guard_msgs in
#opsem_eval nestedDefaults .c1 .c1 .c1 .c1 .c1 .c1
def nestedOverlaps (a b c : Bool) (n : Nat) : Nat :=
  match a, b, c with
  | true, true, true => 1
  | _, _, _ => match a, b, c with
  | true, true, false => 2
  | _, _, _ => match a, b, c with
  | true, false, true => 3
  | _, _, _ => match a, b, c with
  | true, false, false => 4
  | _, _, _ => match a, b, c with
  | false, true, true => 5
  | _, _, _ => match a, b, c with
  | false, true, false => 6
  | _, _, _ => match a, b, c with
  | false, false, true => 7
  | _, _, _ => n
/-- info: 9 -/
#guard_msgs in
#opsem_eval nestedOverlaps false false false 9

def before (n : Nat) := n
@[noinline] def callsBefore (n : Nat) := before n
def after' (n : Nat) := n + 4
@[implemented_by after'] def after (n : Nat) := n
@[csimp] theorem before_eq : @before = @after := rfl
/-- info: 5 -/
#guard_msgs in
#opsem_eval callsBefore 1
def self (n : Nat) := n
@[csimp] theorem self_eq : @self = @self := rfl
/-- maximum number of heartbeats (1000) has been reached -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 1000 in
#opsem_eval self 1
elab "manyAppends%" : term => (List.range 300).foldlM (init := toExpr [1]) fun e _ => mkAppM ``HAppend.hAppend #[e, toExpr [1]]
/-- info: 301 -/
#guard_msgs in
#opsem_eval List.length manyAppends%

/-- info: 2 -/
#guard_msgs in
#opsem_eval Nat.pred 3
/-- info: 3 -/
#guard_msgs in
#opsem_eval Nat.log2 8
/-- info: (List.cons 14 (List.cons 11 List.nil)) -/
#guard_msgs in
#opsem_eval let rec f : Nat → Nat | 0 => 10 | n + 1 => f n + 1; [f 4, f 1]
/-- info: timeout -/
#guard_msgs in
#opsem_eval (3, spin 0).1
/-- info: timeout -/
#guard_msgs in
#opsem_eval withPtrEq 5 5 (fun _ => spin 0 == spin 0) (by simp)
@[noinline] def getFn (p : (Nat → Nat) × Nat) : Nat → Nat := p.1
partial def spinFn (n : Nat) : (Nat → Nat) × Nat := spinFn (n + 1)
@[noinline] def ignoreImplicit (b : Bool) (f : {_ : Nat} → Nat) : Nat := if b then @f 0 else 42
/-- info: 42 -/
#guard_msgs in
#opsem_eval ignoreImplicit false fun {n} => getFn (spinFn 0) n
/-- info: timeout -/
#guard_msgs in
#opsem_eval let _ := spin 0; fun x : Nat => x
/-- info: <Nat.add 1> -/
#guard_msgs in
#opsem_eval Nat.add 1
/-- info: <fun> -/
#guard_msgs in
#opsem_eval fun (α : Type _) (x : α) => x
/--
error: don't know how to synthesize implicit argument `α`
  @List.nil ?m.1
context:
⊢ Type ?u.1
-/
#guard_msgs in
#opsem_eval []
section
variable (n : Nat)
/-- error: Unknown identifier `n` -/
#guard_msgs in
#opsem_eval n + 1
/--
error: unsolved goals
⊢ 1 = 2
-/
#guard_msgs in
#opsem_eval (⟨1, by skip⟩ : {n : Nat // n = 2}).1
/-- error: Unknown identifier `n` -/
#guard_msgs in
#opsem_eval let rec f : Nat → Nat | 0 => n | k + 1 => f k; f 2
end
def _opsem := 17
/-- info: 42 -/
#guard_msgs in
#opsem_eval 42
/--
error: cannot infer the type of
  sorry
-/
#guard_msgs in
#opsem_eval sorry
/-- info: (Add.mk <Nat.add>) -/
#guard_msgs in
#opsem_eval (inferInstance : Add Nat)
/-- info: 0 -/
#guard_msgs in
set_option opsem.fuel 100 in
#opsem_eval count 0
/-- info: timeout -/
#guard_msgs in
set_option opsem.fuel 10 in
#opsem_eval count 50

def nested : Nat → Nat | 0 => 0 | n + 1 => match nested n with | 0 => 1 | 1 => 2 | k => k
/-- info: 2 -/
#guard_msgs in
#opsem_eval nested 40
def nested2 : Nat → Nat × Nat | 0 => (0, 1) | n + 1 => match nested2 n, nested2 n with | (a, _), (_, b) => (b, a)
/-- info: (Prod.mk 0 1) -/
#guard_msgs in
#opsem_eval nested2 8

set_option genCtorIdx false in
inductive Manual | foo | bar
def Manual.index : Manual → Nat | .foo => 3 | .bar => 4
@[implemented_by Manual.index] def Manual.ctorIdx (_ : Manual) : Nat := 8
/-- info: 4 -/
#guard_msgs in
#opsem_eval Manual.bar.ctorIdx
set_option genCtorIdx false in
inductive Tagged | foo | bar
unsafe def Tagged.read (x : Tagged) := getObjTagNat x
@[implemented_by Tagged.read] opaque Tagged.ctorIdx : Tagged → Nat
/-- info: 1 -/
#guard_msgs in
#opsem_eval Tagged.bar.ctorIdx
/-- info: 2 -/
#guard_msgs in
#opsem_eval Col3.b.ctorIdx

inductive Day | m | t | w (x : Nat) | h (y : Nat) | f
def score (d : Day) : Nat := match d with | .w n => n + 1 | _ => 40
/-- info: 8 -/
#guard_msgs in
#opsem_eval @score._sparseCasesOn_1 (fun _ => Nat) Day.m id (fun {_} => 8)

@[extern "bad"] opaque bad : Nat → Nat
/-- info: stuck; the program mentions constants without a model: OpSem.Examples.bad -/
#guard_msgs in
#opsem_eval let n := match "a" with | ⟨⟨⟨_⟩⟩, _⟩ => 40; bad n
/-- info: stuck; the program mentions constants without a model: OpSem.Examples.bad -/
#guard_msgs in
#opsem_eval (if true then lcUnreachable else bad 3 : Nat)

/-- info: 4 -/
#guard_msgs in
#opsem_eval (Nat.rec (motive := fun _ => Nat) 1 (fun _ k => k + 1) 3 : Nat)
def onlyBranch (b : Bool) (n : Nat) : Nat := let x := spin n; if b then x + x else 3
/-- info: timeout -/
#guard_msgs in
#opsem_eval onlyBranch false 0
class Two (n : Nat) where
  a : Nat
  b : Nat
instance spinInst (n : Nat) : Two n := match spin n with | 0 => ⟨3, 4⟩ | _ => ⟨4, 5⟩
def lateInst (b : Bool) (n : Nat) : Nat := if b then (spinInst n).a + (spinInst n).b else 3
/-- info: 3 -/
#guard_msgs in
#opsem_eval lateInst false 0
inductive Late | a (n : Nat) | b (n : Nat)
with
  @[computed_field] cost : Late → Nat | .a n => spin n | .b n => n
@[noinline] def mkLate (n : Nat) : Late := .a n
def lateField (n : Nat) : Nat := match mkLate n with | .a k => k | .b _ => 9
/-- info: 5 -/
#guard_msgs in
#opsem_eval lateField 5
@[macro_inline] def delay (n : Nat) : Nat := choose false fun _ => n
def delayed (n : Nat) : Nat := True.casesOn (motive := fun _ => Nat → Nat) trivial delay (spin n)
/-- info: 7 -/
#guard_msgs in
#opsem_eval delayed 0

def liftDelay (n : Nat) : Nat :=
  Quot.lift (r := fun a b : Nat => a = b) delay (fun _ _ h => congrArg delay h) (Quot.mk _ (spin n))
/-- info: timeout -/
#guard_msgs in
#opsem_eval liftDelay 0
@[macro_inline] def dbl (n : Nat) : Nat := n + n
@[noinline] def mkq (n : Nat) : Quot fun a b : Nat => a = b := Quot.mk _ n
macro "lifts% " k:num : term =>
  k.getNat.foldM (init := Lean.Syntax.mkNumLit "1") fun _ _ e => `(Quot.lift dbl (fun _ _ h => congrArg dbl h) (mkq $e))
/-- info: 1048576 -/
#guard_msgs in
#opsem_eval lifts% 20

inductive Nb | a | b
unsafe def Nb.recImpl {motive : Nb → Sort u} (a : motive .a) (_ : motive .b) (t : Nb) : motive t := unsafeCast a
attribute [implemented_by Nb.recImpl] Nb.rec
/-- info: 1 -/
#guard_msgs in
#opsem_eval (Nb.rec 1 2 Nb.b : Nat)

end Examples

end OpSem
