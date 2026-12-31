import OpSem.Frontend.Prep
import OpSem.Expr.Eval
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

/-- The models of primitive functions. -/
def prims (env : Environment) : List (Name × Expr.Decl) :=
  let nat? : Expr.Val → Option Nat | .lit (.natVal n) => some n | _ => none
  let nat n := Expr.Val.lit (.natVal n)
  let bool (b : Bool) := Expr.Val.data (if b then ``true else ``false) []
  let op f := .prim 2 fun | [a, b] => return f (← nat? a) (← nat? b) | _ => none
  let dec f := op fun a b => Expr.Val.data ``Decidable.intro [bool (f a b), .erased]
  -- The runtime tag of a constructor is its index in inductive types without a builtin representation.
  let tag : List Expr.Val → Option Expr.Val := fun args => do
    let [_, .data k _] := args | none
    let some (.ctorInfo cv) := env.find? k | none
    let some (.inductInfo iv) := env.find? cv.induct | none
    guard (iv.numCtors > 1 && !isRuntimeBuiltinType cv.induct)
    return nat cv.cidx
  [(``getObjTagNat, .prim 2 tag),
   (``Nat.zero, .prim 0 fun _ => some (nat 0)),
   (``Nat.succ, .prim 1 fun | [a] => return nat ((← nat? a) + 1) | _ => none),
   (``Nat.add, op fun a b => nat (a + b)), (``Nat.sub, op fun a b => nat (a - b)),
   (``Nat.mul, op fun a b => nat (a * b)),
   (``Nat.beq, op fun a b => bool (a == b)), (``Nat.ble, op fun a b => bool (a.ble b)),
   (``Nat.div, op fun a b => nat (a / b)), (``Nat.mod, op fun a b => nat (a % b)),
   (``Nat.pow, op fun a b => nat (a ^ b)), (``Nat.gcd, op fun a b => nat (a.gcd b)),
   (``Nat.land, op fun a b => nat (a &&& b)), (``Nat.lor, op fun a b => nat (a ||| b)),
   (``Nat.xor, op fun a b => nat (a ^^^ b)), (``Nat.shiftLeft, op fun a b => nat (a <<< b)),
   (``Nat.shiftRight, op fun a b => nat (a >>> b)),
   (``Nat.pred, .prim 1 fun | [a] => return nat ((← nat? a) - 1) | _ => none),
   (``Nat.log2, .prim 1 fun | [a] => return nat (← nat? a).log2 | _ => none),
   (``Nat.decEq, dec (· == ·)), (``Nat.decLt, dec Nat.blt), (``Nat.decLe, dec Nat.ble),
   (``Quot.mk, .ctor 2 1), (``lcUnreachable, .prim 0 fun _ => none),
   (``ByteArray.data, .prim 1 fun | [v] => v.field? ``ByteArray.mk 0 | _ => none),
   (``String.toByteArray, .prim 1 fun | [v] => v.field? ``String.ofByteArray 0 | _ => none),
   (``Quot.lcInv, .prim 3 fun | [_, _, q] => q.field? ``Quot.mk 0 | _ => none)]

/-- `fun α r β f h q => f (Quot.lcInv q)`. -/
def quotLift : Expr :=
  (List.range 6).foldl (init := .app (.bvar 2) (mkApp3 (.const ``Quot.lcInv []) (.bvar 5) (.bvar 4) (.bvar 0)))
    fun b _ => .lam `x box b .default

/-- The definition of `c` as the compiler sees it. -/
def body? (c : Name) : MetaM (Option Expr) := do
  let some ci ← CompilerM.run (getDeclInfo? c) | return none
  let some v := ci.value? (allowOpaque := true) | return none
  return some (← prep (← lambdaTelescope v fun xs b => do mkLambdaFVars xs (← etaExpand b)))

/-- Whether Lean overrides `c` to store or retrieve computed fields. -/
def hasGeneratedImpl (env : Environment) (c : Name) : Bool :=
  Elab.ComputedFields.computedFieldAttr.hasTag env c ||
  match env.find? c with
  | some (.ctorInfo cv) => (Compiler.getImplementedBy? env (mkCasesOnName cv.induct)).isSome
  | _ => false

/-- The declaration of `c`, or `none` if `c` has no model. -/
def decl? (c : Name) : MetaM (Option Expr.Decl) := do
  let env ← getEnv
  if let some d := (prims env).lookup c then return some d
  if let some d ← elim? c then return some d
  if let some c' := (Compiler.getImplementedBy? env c).filter fun _ => !hasGeneratedImpl env c then
    return some (.defn (.const c' []))
  if isExtern env c || hasInitAttr env c then return none
  match env.find? c with
  | some (.ctorInfo cv) => return some (.ctor cv.numParams cv.numFields)
  | some (.quotInfo { kind := .lift, .. }) => return some (.defn quotLift)
  | some (.defnInfo _) | some (.opaqueInfo _) => return (← body? c).map .defn
  | _ => return none

/-- Adds the declarations that `cs` reach. The second result lists the constants without a model. -/
partial def reach (cs : List Name) (ds : NameMap Expr.Decl := {}) (missing : List Name := []) (seen : NameSet := {}) :
    MetaM (Expr.Decls × List Name) := do
  checkSystem "reach"
  match cs with
  | [] =>
    let env ← getEnv
    let structCtor S := match env.find? S with
      | some (.inductInfo { ctors := [k], .. }) => some k
      | _ => none
    return (⟨ds.find?, structCtor⟩, missing.reverse)
  | c :: cs =>
    if seen.contains c then return ← reach cs ds missing seen
    let seen := seen.insert c
    let some d ← decl? c
      | return ← reach cs ds (if (← getConstInfo c) matches .inductInfo _ then missing else c :: missing) seen
    let uses := if let .defn b := d then b.getUsedConstants.toList else []
    reach (uses ++ cs) (ds.insert c d) missing seen

register_option opsem.fuel : Nat := {
  defValue := 10000
  descr := "(OpSem) the fuel of `#opsem_eval`"
}

/-- The outcome of `e`, and the constants without a model that `e` reaches. -/
def run (e : Expr) : MetaM (Run Expr.Val × List Name) := do
  let e ← prep e
  let (Δ, missing) ← reach e.getUsedConstants.toList
  return (Expr.eval Δ e {} (opsem.fuel.get (← getOptions)), missing)

partial def Expr.Val.show : Val → String
  | .erased => "◾" | .lit (.natVal n) => toString n | .lit (.strVal s) => toString (repr s)
  | .lit (.byteArrayVal b) => s!"bytes {b.toList}"
  | .data c [] => toString c
  | .data c as => s!"({c} {" ".intercalate (as.map Val.show)})"
  | .pap c as => s!"<{" ".intercalate (toString c :: as.map Val.show)}>"
  | .clo .. => "<fun>"

def Run.show (f : α → String) : Run α → String
  | .timeout => "timeout" | .stuck => "stuck" | .ok v => f v

end OpSem
