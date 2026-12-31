import OpSem.Frontend.Command
import Std
open Lean Meta Elab Term

/-! Compares the semantics of `Expr` and of pure LCNF with compiled code on functions of the standard library. -/

namespace OpSem

namespace Examples

/-- The arguments of each type. -/
def samples : TermElabM (List (Expr × List Expr)) := do
  [(← `(Nat), [← `(0), ← `(5)]), (← `(Bool), [← `(true), ← `(false)]), (← `(Unit), [← `(())]),
   (← `(String), [← `("ab")]), (← `(Ordering), [← `(.lt), ← `(.eq)]), (← `(Nat × Nat), [← `((3, 4))]),
   (← `(List Nat), [← `([]), ← `([3, 1, 2])]), (← `(Option Nat), [← `(none), ← `(some 4)]),
   (← `(List Bool), [← `([true, false])]), (← `(List (Nat × Nat)), [← `([(1, 2), (3, 4)])]),
   (← `(List (List Nat)), [← `([[1], [2, 3]])]), (← `(List (Option Nat)), [← `([some 1, none])]),
   (← `(Option (Option Nat)), [← `(some (some 4))]), (← `(Except Nat Nat), [← `(.ok 1), ← `(.error 1)]),
   (← `(Sum Nat Nat), [← `(.inl 1), ← `(.inr 2)]), (← `(Nat → Nat), [← `(fun x => x + 1)]),
   (← `(Nat → Bool), [← `(fun x => x == 1)]), (← `(Nat → Nat → Nat), [← `(fun x y => x + 2 * y)]),
   (← `(Nat → Nat → Bool), [← `(fun x y => x.ble y)]), (← `(Nat → List Nat), [← `(fun x => [x, x])]),
   (← `(Nat → Option Nat), [← `(fun x => if x == 1 then none else some x)]),
   (← `(Nat → Nat × Nat), [← `(fun x => (x, x + 1))]), (← `(Unit → Nat), [← `(fun _ => 9)]),
   (← `(Unit → List Nat), [← `(fun _ => [9])]), (← `(Unit → Option Nat), [← `(fun _ => some 9)])].mapM
    fun (t, vs) => do
      let t ← elabType t
      return (t, ← vs.mapM fun v => do instantiateMVars (← elabTermEnsuringType v.raw t <* synthesizeSyntheticMVarsNoPostponing))

/-- The applications of `e` to samples. Types are `Nat`, type constructors are `Option`, instances are
inferred, and hypotheses are decided. -/
partial def applications (ss : List (Expr × List Expr)) (e : Expr) : MetaM (List Expr) := do
  let .forallE _ t _ bi ← whnfR (← inferType e) | return [e]
  let as ← do
    if t.isProp then pure []
    else if ← isTypeFormerType t then pure [if (← whnfR t).isSort then .const ``Nat [] else .const ``Option [.zero]]
    else if bi.isInstImplicit then pure (← synthInstance? t).toList
    else if ← isProp t then
      let some d ← synthInstance? (mkApp (.const ``Decidable []) t) | return []
      pure (if (← whnfD (mkApp2 (.const ``Decidable.decide []) t d)).isConstOf ``true then [mkApp (.const ``lcProof []) t] else [])
    else pure (((← ss.findM? fun s => withReducible (isDefEq s.1 t)).map (·.2)).getD [])
  return (← as.mapM fun a => do
    if ← isDefEq t (← inferType a) then applications ss (.app e a) else return []).flatten

/-- The value that compiled code computes for `e`, as a term. -/
unsafe def compiled? (e : Expr) : MetaM (Option Expr) := do
  try
    let t ← inferType e
    let some i ← synthInstance? (← mkAppM ``ToExpr #[t]) | return none
    return some (← evalExpr Expr (.const ``Expr []) (← mkAppOptM ``toExpr #[t, i, e])
      (safety := .unsafe))
  catch _ => return none

partial def sameVal : Expr.Val → Expr.Val → Bool
  | .erased, .erased => true
  | .lit l, .lit l' => l == l'
  | v, w => match v.toCtor?, w.toCtor? with
    | some (k, vs), some (k', ws) => k == k' && vs.length == ws.length && (vs.zip ws).all fun (v, w) => sameVal v w
    | _, _ => false

/-- Whether to test `c`. Functions that panic or print a trace write to the console. -/
def isTested (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .defnInfo _ | .opaqueInfo _) && !ci.isUnsafe && !c.isInternalDetail && c.isStr && !isNoncomputable env c &&
  !(toString c).contains '!' && !["dbg", "panic", "outOfBounds"].any (c.getString!.startsWith ·) &&
  ![`Lean, `IO].any (·.isPrefixOf c) &&
  (env.getModuleIdxFor? c).any fun i => [`Init, `Std.Data].any (·.isPrefixOf env.header.moduleNames[i]!)

/-- Tests the applications of the functions in the standard library to samples. -/
unsafe def compare : TermElabM Unit := do
  let ss ← samples
  let env ← getEnv
  let cs := env.constants.fold (fun cs c ci => if isTested env c ci then cs.push c else cs) #[]
  let mut agree : Nat := 0
  let mut stuck : Nat := 0
  for c in cs.qsort Name.lt do
    let us := (← getConstInfo c).levelParams
    let mut es := []
    for u in [Level.one, .zero] do
      if es.isEmpty then
        es ← try applications ss (.const c (us.map fun _ => u)) catch _ => pure []
    for e in es.take 8 do
      let some r ← compiled? e | continue
      let v ← run e
      let w ← runLCNF e
      if v.show (·.show) != w.show (·.show) then logError m!"{e}: Expr {v.show (·.show)}, LCNF {w.show (·.show)}"
      match v, ← run r with
      | .stuck, _ => stuck := stuck + 1
      | .ok v, .ok w => if sameVal v w then agree := agree + 1 else logError m!"{e}: {v.show} and {w.show}"
      | _, _ => logError m!"{e}: timeout"
  logInfo m!"agree {agree}, stuck {stuck}"

/-- info: agree 975, stuck 459 -/
#guard_msgs in
set_option maxHeartbeats 0 in
#eval compare

end Examples

end OpSem
