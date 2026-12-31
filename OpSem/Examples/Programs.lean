import OpSem.Frontend.Command
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

namespace Examples

def v (n : Nat) : FVarId := ⟨.num `x n⟩
def l (n : Nat) (e : LetValue .pure) : LetDecl .pure := ⟨v n, `x, .sort 0, e⟩

/-- `jp x₁ x₂ := (let x₃ := Pair x₂ x₂; return x₃); let x₄ := 3; jmp x₁ x₄` -/
def joined : Code .pure :=
  .jp (.mk (v 1) `j #[⟨v 2, `x, .sort 0, false⟩] (.sort 0)
    (.let (l 3 (.const `Pair [] #[.fvar (v 2), .fvar (v 2)])) (.return (v 3)))) <|
  .let (l 4 (.lit (.nat 3))) <| .jmp (v 1) #[.fvar (v 4)]

example : LCNF.Pure.eval ⟨fun c => if c = `Pair then some (.ctor 0 2) else none, fun _ => [], fun _ => none⟩ joined (fun _ => none) (n + 9) =
    .ok (.data `Pair [.lit (.nat 3), .lit (.nat 3)]) := rfl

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
/-- info: stuck -/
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
/-- info: Expr: stuck
LCNF: 42 -/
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
/-- info: stuck -/
#guard_msgs in
#opsem_eval look3

/-- `let x₁ := ◾; cases x₁ | _ => x₂`, where `x₁ : T` -/
def erasedDefault (T : Name) (ks : List (Name × Nat)) : Run LCNF.Pure.Val :=
  LCNF.Pure.eval ⟨fun _ => none, fun _ => ks, fun _ => none⟩ (.let (l 1 .erased) (.cases (.mk T (.sort 0) (v 1)
    #[.default (.return (v 2))]))) (fun _ => some (.lit (.nat 2))) 9
/-- `cases true | _ => 2 | true => 3` -/
example : LCNF.Pure.eval Δ (.cases (.mk ``Bool (.sort 0) (v 1) #[.default (.return (v 2)), .alt ``true #[] (.return (v 3))]))
    (fun x => if x = v 1 then some (.data ``true []) else if x = v 2 then some (.lit (.nat 2)) else some (.lit (.nat 3))) 9 =
    .ok (.lit (.nat 3)) := rfl
example : erasedDefault ``PUnit [(``PUnit.unit, 0)] = .ok (.lit (.nat 2)) := rfl
example : erasedDefault ``Bool [(``false, 0), (``true, 0)] = .stuck := rfl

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
/-- info: stuck -/
#guard_msgs in
#opsem_eval Sized.leaf.size

/-- info: 5 -/
#guard_msgs in
#opsem_eval @Eq.ndrec Nat (spin 1) (fun _ => Nat) 5 (spin 1) rfl
/-- info: 5 -/
#guard_msgs in
#opsem_eval @Eq.recOn Nat (spin 1) (fun _ _ => Nat) (spin 1) rfl 5
/--
info: Expr: 5
LCNF: rejected: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'HEq.ndrec', which is 'noncomputable'
-/
#guard_msgs in
#opsem_eval @HEq.ndrec Nat (spin 1) (fun _ => Nat) 5 Nat (spin 1) HEq.rfl
/-- info: 7 -/
#guard_msgs in
#opsem_eval And.rec (motive := fun _ => Nat → Nat) (fun _ _ x => x + 3) (And.intro trivial trivial) 4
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
/--
info: Expr: 5
LCNF: rejected: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'varSides', which is 'noncomputable'
-/
#guard_msgs in
#opsem_eval let _f := varSides; 5
@[noinline] def ignore {α : Type} (_ : α) : Nat := 42
/-- info: 42 -/
#guard_msgs in
#opsem_eval ignore (Prod.mk (β := Nat) (spin 1))
/-- info: 42 -/
#guard_msgs in
#opsem_eval ignore (@Empty.rec (fun _ => Nat))
/--
info: Expr: stuck
LCNF: rejected: `lcUnreachable` not supported by code generator; consider marking definition as `noncomputable`
-/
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

/-- info: (List.cons 14 (List.cons 11 List.nil)) -/
#guard_msgs in
#opsem_eval let rec f : Nat → Nat | 0 => 10 | n + 1 => f n + 1; [f 4, f 1]
/-- info: timeout -/
#guard_msgs in
#opsem_eval (3, spin 0).1
/--
info: Expr: timeout
LCNF: stuck
-/
#guard_msgs in
#opsem_eval withPtrEq 5 5 (fun _ => spin 0 == spin 0) (by simp)
@[noinline] def getFn (p : (Nat → Nat) × Nat) : Nat → Nat := p.1
partial def spinFn (n : Nat) : (Nat → Nat) × Nat := spinFn (n + 1)
@[noinline] def ignoreImplicit (b : Bool) (f : {_ : Nat} → Nat) : Nat := if b then @f 0 else 42
/--
info: Expr: 42
LCNF: timeout
-/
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
def boxF {β : Type u} (b : Bool) (f g : Nat → β) : Option (Nat → β) := some (match b with | true => f | false => g)
def boxG {β : Nat → Type u} (f : {x : Nat} → β x) : Option ({x : Nat} → β x) := some (fun {_} => f)
/--
info: Expr: (Option.some ◾)
LCNF: (Option.some <fun>)
-/
#guard_msgs in
#opsem_eval boxF true (fun _ => Nat) (fun _ => Bool)
/--
info: Expr: (Option.some <fun>)
LCNF: (Option.some ◾)
-/
#guard_msgs in
#opsem_eval boxG (β := fun _ => Type) (@fun _ => Nat)

section
variable (n : Nat)
/-- error: cannot evaluate the variable `n` -/
#guard_msgs in
#opsem_eval n + 1
end
/-- error: Unknown constant `_opsem` -/
#guard_msgs in
#print _opsem

end Examples

end OpSem
