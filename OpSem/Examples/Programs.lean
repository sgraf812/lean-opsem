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

example : LCNF.Pure.eval ⟨fun c => if c = `Pair then some (.ctor 0 2) else none, fun _ => []⟩ joined (fun _ => none) (n + 9) =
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
/-- info: lit -/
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
/-- info: lit -/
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
  LCNF.Pure.eval ⟨fun _ => none, fun _ => ks⟩ (.let (l 1 .erased) (.cases (.mk T (.sort 0) (v 1)
    #[.default (.return (v 2))]))) (fun _ => some (.lit (.nat 2))) 9
example : erasedDefault ``PUnit [(``PUnit.unit, 0)] = .ok (.lit (.nat 2)) := rfl
example : erasedDefault ``Bool [(``false, 0), (``true, 0)] = .stuck := rfl

end Examples

end OpSem
