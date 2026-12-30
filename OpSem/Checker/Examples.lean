import OpSem.Checker.Survey
open Lean Meta Lean.Compiler.LCNF

namespace OpSem.Checker.Examples

def twice (n : Int) (b : Bool) : String :=
  let p (n : Int) : String := if n < 10 then "0" else "1"
  let s := p (n / 3600) ++ "a"
  if b then s else s ++ p n

def alias (f : Nat → Nat) (b : Bool) : Nat :=
  let g := fun x => f (f x)
  let h := g
  if b then h 1 else 0

def caseArgs (o : Option Nat) (n : Nat) : Nat :=
  (match o with
    | some a => fun b => a + b
    | none => fun b => b) n

def dflt : Nat → Nat
  | 5 => 1
  | _ => 2

def shared (a b : Bool) (n : Nat) : Nat :=
  match a, b with
  | true, true => 0
  | _, _ => n + n

def join (a : Option Nat) (n : Nat) : Nat :=
  let x := match a with
    | some 0 => n
    | some _ => n + 1
    | none => 0
  x * x

def late (f : Nat → Nat) (b : Bool) (n : Nat) : Nat :=
  if b then f n else 0

def swap (a b : Nat) : Nat × Nat := (a, b)

partial def mapCode (g : LetDecl .pure → Code .pure → Option (Code .pure)) : Code .pure → Code .pure
  | .let d k => (g d k).getD (.let d (mapCode g k))
  | .cases (.mk T r x alts) => .cases (.mk T r x (alts.map fun
    | .alt K ps c => .alt K ps (mapCode g c)
    | .default c => .default (mapCode g c)))
  | c => c

/-- Moves the first call `f n` of an alternative in front of its `cases`. -/
def hoist (d : LetDecl .pure) : Code .pure → Option (Code .pure)
  | .cases (.mk T r x alts) => do
    for h : i in [0:alts.size] do
      if let .alt K ps (.let c@{ value := .fvar .., .. } k) := alts[i] then
        return .let d (.let c (.cases (.mk T r x (alts.set! i (.alt K ps k)))))
    none
  | _ => none

/-- Exchanges the last two arguments of the first constant that has two variables as arguments. -/
def exchange (d : LetDecl .pure) (k : Code .pure) : Option (Code .pure) := do
  let .const c us as := d.value | none
  let #[p, q, .fvar a, .fvar b] := as | none
  return .let { d with value := .const c us #[p, q, .fvar b, .fvar a] } k

def run (c : Name) (g : LetDecl .pure → Code .pure → Option (Code .pure) := fun _ _ => none) :
    MetaM String := do
  let some d ← lcnfOf c | return "no LCNF"
  let .code code := d.value | return "extern"
  match (← checkDecl c d (mapCode g code)).outcome with
  | .ok => return "ok"
  | .convert m => return s!"convert: {m}"
  | .readback m => return s!"readback: {m}"

def runAll (cs : List Name) : MetaM Unit := do
  for c in cs do IO.println s!"{c.componentsRev.head!}: {← run c}"

/--
info: twice: ok
alias: ok
caseArgs: ok
late: ok
swap: ok
loop: ok
mapMonoM: ok
toNat!: ok
-/
#guard_msgs in
#eval runAll [``twice, ``alias, ``caseArgs, ``late, ``swap, ``List.mapTR.loop, ``List.mapMonoM,
  ``String.Slice.toNat!]

/--
info: dflt: ok
shared: readback: default alternative
join: readback: join point of a shared alternative
hasFinished: readback: join point of a shared alternative
-/
#guard_msgs in
#eval runAll [``dflt, ``shared, ``join, ``IO.hasFinished]

/--
info: convert: let without a source evaluation: fvar/1
-/
#guard_msgs in
#eval do IO.println (← run ``late hoist)

/--
info: convert: source fvar/0, target fvar/0
-/
#guard_msgs in
#eval do IO.println (← run ``swap exchange)

/-! Handwritten pairs. The variables `f`, `n` and `b` are parameters, so `f n` is an unknown call. -/

def lams (xs : List Name) (e : Expr) : Expr := xs.foldr (fun x e => .lam x ◾ e .default) e
def bind (v b : Expr) : Expr := .letE `x ◾ v b false
def ite (b x y : Expr) : Expr := mkApp4 (.const ``Bool.casesOn [1]) ◾ b x y
def zero : Expr := .lit (.natVal 0)

def pair (e e' : Expr) : MetaM Unit := do
  match (← convert e e').result with
  | .ok _ => IO.println "ok"
  | .error m => IO.println m

@[extern "opsem_tick"] opaque tick : BaseIO Nat

def Endo := Nat → Nat

instance : Nonempty Endo := ⟨id⟩

@[extern "opsem_endo"] opaque endo : Endo

/--
info: let without a source evaluation: fvar/1
-/
#guard_msgs in
#eval pair (lams [`f, `b, `n] (bind (ite (.bvar 1) (.bvar 0) (.app (.bvar 2) (.bvar 0))) (.bvar 0)))
  (lams [`f, `b, `n] (bind (.app (.bvar 2) (.bvar 0)) (bind (ite (.bvar 2) (.bvar 1) (.bvar 0)) (.bvar 0))))

/--
info: let without a source evaluation: fvar/1
-/
#guard_msgs in
#eval pair (lams [`f, `n] zero)
  (lams [`f, `n] (bind (.app (.bvar 1) (.bvar 0)) (bind (lams [`y] zero) (bind (.app (.bvar 0) (.bvar 1)) (.bvar 0)))))

/--
info: η-expansion of the call fvar/1
-/
#guard_msgs in
#eval pair (lams [`f, `k, `n] (.app (.bvar 1) (lams [`y] (mkApp2 (.bvar 3) (.bvar 1) (.bvar 0)))))
  (lams [`f, `k, `n] (bind (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0))))

/--
info: η-expansion of the call Bool.casesOn/4
-/
#guard_msgs in
#eval pair (lams [`f, `b] (lams [`y] (.app (ite (.bvar 1) (.bvar 2) (.bvar 2)) (.bvar 0))))
  (lams [`f, `b] (ite (.bvar 0) (.bvar 1) (.bvar 1)))

/--
info: let without a source evaluation: OpSem.Checker.Examples.tick/1
-/
#guard_msgs in
#eval pair (lams [`w] zero) (lams [`w] (bind (.app (.const ``tick []) (.bvar 0)) zero))

/--
info: let without a source evaluation: OpSem.Checker.Examples.endo/1
-/
#guard_msgs in
#eval pair (lams [`n] zero) (lams [`n] (bind (.app (.const ``endo []) (.bvar 0)) zero))

/-! `toLCNF` η-reduces `fun {α} => PostconditionT.pure (toPure inst) α`, which evaluates `toPure inst`
outside the function. -/

/--
info: runK: ok
convert: let without a source evaluation: proj Applicative 1
-/
#guard_msgs in
#eval do
  runAll [``Continue.runK]
  IO.println (← run ``Std.Iterators.instMonadPostconditionT)

end OpSem.Checker.Examples
