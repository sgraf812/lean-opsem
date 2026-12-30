import OpSem.BigStep.Command
import OpSem.Examples.Programs
open Lean OpSem OpSem.Examples

/-- info: "3" -/
#guard_msgs in #eval show? (eval Δex (.app (c `id) (nat 3)))

/-- info: "K 1" -/
#guard_msgs in #eval show? (eval Δex (.app (c `K) (nat 1)))

/-- info: "1" -/
#guard_msgs in #eval show? (eval Δex (mkAppN (c `K) #[nat 1, nat 2]))

/-- info: "T3 3 1 2" -/
#guard_msgs in #eval show? (eval Δex (mkAppN (c `rot) #[nat 1, nat 2, nat 3]))

/-- info: "1" -/
#guard_msgs in #eval show? (eval Δex (mkAppN (lam (lam (.bvar 1))) #[nat 1, nat 2]))

/-- info: "1" -/
#guard_msgs in #eval show? (eval Δex (mkAppN (c `id) #[c `K, nat 1, nat 2]))

/-- info: "1" -/
#guard_msgs in #eval show? (eval Δex (mkAppN (c `B.casesOn) #[.sort 0, c `T, c `loop, nat 1]))

/-- info: "S (S (S (S Z)))" -/
#guard_msgs in #eval show? (eval Δex (.app (c `double) (.app (c `S) (.app (c `S) (c `Z)))))

/-- info: "2" -/
#guard_msgs in #eval show? (eval Δex (.proj `Pair 1 (mkAppN (c `Pair.mk) #[.sort 0, .sort 0, nat 1, nat 2])))

/-- info: "◾" -/
#guard_msgs in #eval show? (eval Δex (.app (c `thm) (nat 1)))

/-- info: "Prop" -/
#guard_msgs in #eval show? (eval Δex (.app (c `id) (.sort 0)))

/-- info: "7" -/
#guard_msgs in #eval show? (eval Δex
  (mkAppN (c `And.casesOn) #[.sort 0, .sort 0, .sort 0, c `thm, lam (lam (nat 7))]))

/-- info: "8" -/
#guard_msgs in #eval show? (eval Δex
  (.letE `x (.sort 0) (nat 4) (mkAppN (c `Nat.add) #[.bvar 0, .bvar 0]) false))

/-- info: "none" -/
#guard_msgs in #eval show? (eval Δex (c `unknown))

/-- info: "none" -/
#guard_msgs in #eval show? (eval Δex (.app (nat 1) (nat 2)))

/-- info: 55 -/
#guard_msgs in
#opsem_eval fib 10

/-- info: 3 -/
#guard_msgs in
#opsem_eval len [1, 2, 3]

/-- info: 10 -/
#guard_msgs in
#opsem_eval if 2 < 3 then 10 else 20

/-- info: 42 -/
#guard_msgs in
#opsem_eval (fun x => x + 1) 41

/-- info: 4 -/
#guard_msgs in
#opsem_eval (3, 4).2

/-- info: [2, 4, 6] -/
#guard_msgs in
#opsem_eval [1, 2, 3].map (· * 2)

/-- info: 5 -/
#guard_msgs in
#opsem_eval (⟨5, by decide⟩ : Fin 10).val

/-- info: "ab" -/
#guard_msgs in
#opsem_eval "a" ++ "b"

/-- info: 5 -/
#guard_msgs in
#opsem_eval count 5

/-- info: 4 -/
#guard_msgs in
#opsem_eval (⟨3, by decide⟩ : {n : Nat // n < 5}).val + 1

/-- info: 3 -/
#guard_msgs in
#opsem_eval match some 3 with | some x => x | none => 0

/-- info: 3 -/
#guard_msgs in
#opsem_eval (fun (α : Type) (x : α) => x) Nat 3

/-- info: 6 -/
#guard_msgs in
#opsem_eval [1, 2, 3].foldl (· + ·) 0

/-- info: 3 -/
#guard_msgs in
#opsem_eval "abc".length

/-- info: Nat × Nat -/
#guard_msgs in
#opsem_eval (Nat × Nat)

/-- info: ◾ -/
#guard_msgs in
#opsem_eval (rfl : 1 = 1)

/-- info: ◾ -/
#guard_msgs in
#opsem_eval (Eq.refl 1 : 1 = 1)

/-- info: 6 -/
#guard_msgs in
#opsem_eval Id.run do
  let mut s := 0
  for i in [1, 2, 3] do s := s + i
  return s

/-- info: false -/
#guard_msgs in
#opsem_eval tst0 ()

/-- info: [fun y => @Bool.casesOn ◾ false ((fun _ => false) ()) ((fun _ => y) ())] -/
#guard_msgs in
#opsem_eval mk ()

/-- info: [fun x x_1 => @Bool.casesOn ◾ true x x_1] -/
#guard_msgs in
#opsem_eval escC ()

/-- info: true -/
#guard_msgs in
#opsem_eval match escC () with | f :: _ => f false true | [] => false

/-- info: 3 -/
#guard_msgs in
#opsem_eval sel true id (fun _ => 0) 3


/-- info: 4 -/
#guard_msgs in
#opsem_eval usesProj 3


/-- info: 3 -/
#guard_msgs in
#opsem_eval usesRec 3


/-- info: 5 -/
#guard_msgs in
#opsem_eval usesHyp (1, 5) ⟨rfl, trivial⟩


/-- info: 5 -/
#guard_msgs in
#opsem_eval usesHyp (1, 5) bar

/-- info: 4 -/
#guard_msgs in
#opsem_eval Quot.lift (fun n : Nat => n + 1) (fun _ _ h => congrArg (· + 1) h) (Quot.mk (fun (a b : Nat) => a = b) 3)

/-- info: stuck; no declaration for [Int.add, Int.ofNat] -/
#guard_msgs in
#opsem_eval (5 : Int) + 1


/-- info: 3 -/
#guard_msgs in
#opsem_eval useT .a 3

/-- info: 5 -/
#guard_msgs in
#opsem_eval usesHyp (1, 5) ⟨T.rec (motive := fun _ => (1, 5).1 = 1) rfl rfl T.a, trivial⟩

/-- info: 3 -/
#guard_msgs in
#opsem_eval Tree.rec (motive := fun _ => Nat) 0 (fun _ x _ a b => a + x + b) (.node (.node .leaf 1 .leaf) 2 .leaf)

/-- info: 3 -/
#guard_msgs in
#opsem_eval Vec.rec (motive := fun _ _ => Nat) 0 (fun x _ ih => x + ih) (Vec.cons 1 (.cons 2 .nil))

/-- info: 3 -/
#guard_msgs in
#opsem_eval Rose.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (fun _ ih => ih + 1) 0 (fun _ _ a b => a + b)
  (.mk [.mk [], .mk []])

/-- info: 2 -/
#guard_msgs in
#opsem_eval Even'.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 0 (fun _ ih => ih + 1) (fun _ ih => ih + 1)
  (.succ (.succ .zero))

/-- info: 2 -/
#guard_msgs in
#opsem_eval T.rec (motive := fun _ => Nat) 1 2 T.b

/-- info: 7 -/
#guard_msgs in
#opsem_eval And.rec (motive := fun _ => Nat) (fun _ _ => 7) bar

/-- info: 7 -/
#guard_msgs in
#opsem_eval Both.rec (motive := fun _ => Nat) (fun _ _ => 7) (⟨rfl, trivial⟩ : Both (1 = 1) True)

/-- info: 2 -/
#guard_msgs in
#opsem_eval (Eq.rec (motive := fun n _ => Fin n) (2 : Fin 3) (rfl : 3 = 3) : Fin 3).val

/-- info: 5 -/
#guard_msgs in
#opsem_eval (cast (rfl : Nat = Nat) 5)

/-- info: 5 -/
#guard_msgs in
#opsem_eval (fun (_ : 1 = 1) => (5 : Nat)) (Eq.mpr rfl rfl)

/-- info: 5 -/
#guard_msgs in
#opsem_eval (fun (_ : 1 = 1 ∨ False) => (5 : Nat)) (Or.rec (fun h => .inl h) (fun h => h.elim) (Or.inl rfl : 1 = 1 ∨ False))

/-- info: Fin (count 5) -/
#guard_msgs in
#opsem_eval Fin (count 5)

/-- info: 5 -/
#guard_msgs in
#opsem_eval (fun (α : Type) (x : α) => x) Nat 5

/-- info: ◾ -/
#guard_msgs in
#opsem_eval (fun (p : Prop) (h : p) => h) True trivial

/-- info: A -/
#guard_msgs in
#opsem_eval A

/-- info: 5 -/
#guard_msgs in
#opsem_eval passType 5

/-- info: "Prop" -/
#guard_msgs in #eval show? (eval Δex (.const `SortOf [.zero]))

/-- info: "Type" -/
#guard_msgs in #eval show? (eval Δex (.const `SortOf [.succ .zero]))

/-- info: stuck -/
#guard_msgs in
#opsem_eval (N.noConfusion badN : Nat)

/-- info: stuck -/
#guard_msgs in
#opsem_eval (let _x : Nat := N.noConfusion badN; 5)

/-- info: 5 -/
#guard_msgs in
#opsem_eval (let _x : Unit → Nat := fun _ => N.noConfusion badN; 5)

/-- info: stuck -/
#guard_msgs in
#opsem_eval (let _x : Nat := Nat.noConfusion badNat; 5)

/-- info: stuck -/
#guard_msgs in
#opsem_eval (let _x : Nat := lcUnreachable; 5)

/-- info: 7 -/
#guard_msgs in
#opsem_eval (N.noConfusion (rfl : N.s .z = N.s .z) (fun _ => 7) : Nat)

/-- info: 7 -/
#guard_msgs in
#opsem_eval (N.s.noConfusion (rfl : N.s .z = N.s .z) (fun _ => 7) : Nat)

/-- info: 7 -/
#guard_msgs in
#opsem_eval (@Nat.noConfusion Nat 3 3 rfl (fun _ => 7) : Nat)

/-- info: 7 -/
#guard_msgs in
#opsem_eval (Col.noConfusion (rfl : Col.r = Col.r) 7 : Nat)

/-- info: 7 -/
#guard_msgs in
#opsem_eval (Bx.mk.noConfusion (rfl : Bx.mk Nat 1 rfl = Bx.mk Nat 1 rfl) (fun _ _ => 7) : Nat)

/-- info: 5 -/
#guard_msgs in
#opsem_eval applyTo0 zeroEq

/-- info: stuck -/
#guard_msgs in
#opsem_eval applyToStuck zeroEq

/-- info: stuck; no declaration for [getObjTagNat] -/
#guard_msgs in
#opsem_eval (Col.noConfusion badCol : Nat)

/-- info: Quot.mk (fun a b => a = b) 3 -/
#guard_msgs in
#opsem_eval Quot.mk (fun (a b : Nat) => a = b) 3

/-- info: 4 -/
#guard_msgs in
#opsem_eval (fun (q : Quot (fun (a b : Nat) => a = b)) => q.lift (fun f => f + 1) (fun _ _ h => congrArg (· + 1) h)) (Quot.mk _ 3)

/-- info: 3 -/
#guard_msgs in
#opsem_eval Quot.lift (r := fun (_ _ : Nat → Nat) => False) (fun f => f 2) (fun _ _ h => h.elim) (Quot.mk _ (· + 1))

/-- info: 5 -/
#guard_msgs in
#opsem_eval Quot.lift (r := fun (_ _ : 1 = 1) => True) (fun _ => 5) (fun _ _ _ => rfl) (Quot.mk _ rfl)

/-- info: 4 -/
#guard_msgs in
#opsem_eval Quot.rec (r := fun (a b : Nat) => a = b) (motive := fun _ => Nat) (fun n => n + 1) (fun _ _ h => by cases h; rfl) (Quot.mk _ 3)

/-- info: 7 -/
#guard_msgs in
#opsem_eval Quotient.liftOn₂ (s₁ := ⟨(· = ·), ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩) (s₂ := ⟨(· = ·), ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩)
  (Quotient.mk _ 3) (Quotient.mk _ 4) (fun a b : Nat => a + b) (fun _ _ _ _ h h' => by cases h; cases h'; rfl)

/-- info: 7 -/
#guard_msgs in
#opsem_eval Add.add 3 4

/-- info: [1, 3] -/
#guard_msgs in
#opsem_eval [(1, 2), (3, 4)].map Prod.fst

/-- info: [some 2, some 3, some 4] -/
#guard_msgs in
#eval show MetaM _ from [``Add.add, ``Prod.fst, ``HAdd.hAdd].filterMapM fun c => do
  match ← cdeclOf c with
  | some (.defn _ n _) => return some (some n)
  | _ => return none
