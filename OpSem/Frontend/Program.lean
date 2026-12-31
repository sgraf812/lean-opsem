import OpSem.Frontend.Prep
import OpSem.Expr.Eval
import OpSem.LCNF.Pure.Eval
open Lean Meta Lean.Compiler.LCNF

namespace OpSem

/-- What the declarations of both languages have in common. -/
structure Lang (V D B : Type) where
  erased : V
  nat : Nat → V
  nat? : V → Option Nat
  data : Name → List V → V
  field : Name → Nat → V → Option V
  defn : B → D
  ctor : Nat → Nat → D
  prim : Nat → (List V → Option V) → D
  alias : Name → B
  quotLift : B
  uses : D → List Name

def prims (L : Lang V D B) : List (Name × D) :=
  let bool (b : Bool) := L.data (if b then ``true else ``false) []
  let op f := L.prim 2 fun | [a, b] => return f (← L.nat? a) (← L.nat? b) | _ => none
  let dec f := op fun a b => L.data ``Decidable.intro [bool (f a b), L.erased]
  [(``Nat.zero, L.prim 0 fun _ => some (L.nat 0)),
   (``Nat.succ, L.prim 1 fun | [a] => return L.nat ((← L.nat? a) + 1) | _ => none),
   (``Nat.add, op fun a b => L.nat (a + b)), (``Nat.sub, op fun a b => L.nat (a - b)),
   (``Nat.mul, op fun a b => L.nat (a * b)),
   (``Nat.beq, op fun a b => bool (a == b)), (``Nat.ble, op fun a b => bool (a.ble b)),
   (``Nat.div, op fun a b => L.nat (a / b)), (``Nat.mod, op fun a b => L.nat (a % b)),
   (``Nat.pow, op fun a b => L.nat (a ^ b)), (``Nat.gcd, op fun a b => L.nat (a.gcd b)),
   (``Nat.land, op fun a b => L.nat (a &&& b)), (``Nat.lor, op fun a b => L.nat (a ||| b)),
   (``Nat.xor, op fun a b => L.nat (a ^^^ b)), (``Nat.shiftLeft, op fun a b => L.nat (a <<< b)),
   (``Nat.shiftRight, op fun a b => L.nat (a >>> b)),
   (``Nat.decEq, dec (· == ·)), (``Nat.decLt, dec Nat.blt), (``Nat.decLe, dec Nat.ble),
   (``Quot.mk, L.ctor 2 1), (``lcUnreachable, L.prim 0 fun _ => none),
   (``ByteArray.data, L.prim 1 fun | [v] => L.field ``ByteArray.mk 0 v | _ => none),
   (``String.toByteArray, L.prim 1 fun | [v] => L.field ``String.ofByteArray 0 v | _ => none),
   (``Quot.lcInv, L.prim 3 fun | [_, _, q] => L.field ``Quot.mk 0 q | _ => none)]

/-- `fun α r β f h q => f (Quot.lcInv q)`. -/
def quotLift : Expr :=
  (List.range 6).foldl (init := .app (.bvar 2) (mkApp3 (.const ``Quot.lcInv []) (.bvar 5) (.bvar 4) (.bvar 0)))
    fun b _ => .lam `x box b .default

/-- Whether Lean generated the implementation `c'` of `c`, for a constructor index or because of a
computed field. -/
def isGeneratedImpl (env : Environment) (c c' : Name) : Bool :=
  (isCtorIdxCore? env c).isSome || c' == c ++ `_override && env.contains (c.getPrefix ++ `_impl)

/-- The declaration of `c`, where `body` gives the declaration of an ordinary definition. -/
def declOf (L : Lang V D B) (body : Name → MetaM (Option B)) (c : Name) : MetaM (Option D) := do
  if let some d := (prims L).lookup c then return some d
  let env ← getEnv
  if (← elim? c).isSome then return none
  if let some c' := (Compiler.getImplementedBy? env c).filter (!isGeneratedImpl env c ·) then
    return some (L.defn (L.alias c'))
  if isExtern env c || hasInitAttr env c then return none
  match env.find? c with
  | some (.ctorInfo cv) => return some (L.ctor cv.numParams cv.numFields)
  | some (.quotInfo { kind := .lift, .. }) => return some (L.defn L.quotLift)
  | some (.defnInfo _) | some (.opaqueInfo _) => return (← body c).map L.defn
  | _ => return none

/-- The definition of `c` as the compiler sees it. -/
def body? (c : Name) : MetaM (Option Expr) := do
  let some ci ← CompilerM.run (getDeclInfo? c) | return none
  let some v := ci.value? (allowOpaque := true) | return none
  return some (← prep (← lambdaTelescope v fun xs b => do mkLambdaFVars xs (← etaExpand b)))

def lcnfBody (c : Name) : MetaM (Option LCNF.Pure.Fn) := do
  let d ← CompilerM.run (toDecl c)
  let .code b := d.value | return none
  return some ⟨LCNF.Pure.paramIds d.params, b⟩

partial def codeConsts (s : NameSet) : Code .pure → NameSet
  | .let d k => codeConsts (match d.value with | .const c .. => s.insert c | _ => s) k
  | .fun (.mk _ _ _ _ b) k | .jp (.mk _ _ _ _ b) k => codeConsts (codeConsts s b) k
  | .cases (.mk T _ _ alts) => alts.foldl (init := s.insert T) fun
    | s, .alt k _ c _ => codeConsts (s.insert k) c
    | s, .default c => codeConsts s c
  | _ => s

/-- The declarations that `cs` reach. -/
partial def reach (L : Lang V D B) (body : Name → MetaM (Option B)) (cs : List Name)
    (m : NameMap D := {}) (seen : NameSet := {}) : MetaM (NameMap D) := do
  match cs with
  | [] => return m
  | c :: cs =>
    if seen.contains c then return ← reach L body cs m seen
    let seen := seen.insert c
    let ks := ((← elim? c).map (·.ctors.map (·.1))).getD []
    let some d ← declOf L body c | return ← reach L body (ks ++ cs) m seen
    reach L body (L.uses d ++ ks ++ cs) (m.insert c d) seen

def Expr.lang : Lang Val Decl Expr where
  erased := .erased
  nat n := .lit (.natVal n)
  nat? | .lit (.natVal n) => some n | _ => none
  data := .data
  field := Val.field?
  defn := .defn
  ctor := .ctor
  prim := .prim
  alias c := .const c []
  quotLift := quotLift
  uses | .defn b => b.getUsedConstants.toList | _ => []

def LCNF.Pure.lang : Lang Val Decl Fn where
  erased := .erased
  nat n := .lit (.nat n)
  nat? | .lit (.nat n) => some n | _ => none
  data := .data
  field := Val.field?
  defn := .defn
  ctor := .ctor
  prim := .prim
  alias c := ⟨[], .let ⟨⟨`r⟩, `r, .sort 0, .const c [] #[]⟩ (.return ⟨`r⟩)⟩
  quotLift := ⟨[], .unreach (.sort 0)⟩
  uses | .defn f => (codeConsts {} f.body).toList | _ => []

def structCtor? (env : Environment) (S : Name) : Option Name :=
  match env.find? S with
  | some (.inductInfo { ctors := [k], .. }) => some k
  | _ => none

/-- The constants that the models of primitive functions use. -/
def primConsts : List Name := [``true, ``false, ``Decidable.intro]

/-- Evaluates `e`. -/
def run (e : Expr) (fuel : Nat := 10000) : MetaM (Run Expr.Val) := do
  let e ← prep e
  let cs := e.getUsedConstants.toList
  let Δ ← reach Expr.lang body? (cs ++ primConsts)
  let mut es : NameMap Expr.Elim := {}
  for c in cs ++ Δ.toList.flatMap fun (_, d) => Expr.lang.uses d do
    if let some e ← elim? c then es := es.insert c e
  return Expr.eval ⟨Δ.find?, es.find?, structCtor? (← getEnv)⟩ e {} fuel

/-- Evaluates the code that `toLCNF` generates for `e`. -/
def runLCNF (e : Expr) (fuel : Nat := 10000) : MetaM (Run LCNF.Pure.Val) := do
  let t ← toLCNFType (← inferType e)
  let code ← CompilerM.run (toLCNF e t)
  let cs := (codeConsts {} code).toList
  let Γ ← reach LCNF.Pure.lang lcnfBody (cs ++ primConsts)
  let mut ts : NameMap (List (Name × Nat)) := {}
  for T in cs ++ Γ.toList.flatMap fun (_, d) => LCNF.Pure.lang.uses d do
    if (← getEnv).find? T matches some (.inductInfo _) then
      if let some e ← elim? (mkCasesOnName T) then ts := ts.insert T e.ctors
  return LCNF.Pure.eval ⟨Γ.find?, fun T => (ts.find? T).getD [], structCtor? (← getEnv)⟩ code (fun _ => none) fuel

partial def Expr.Val.show : Val → String
  | .erased => "◾" | .lit (.natVal n) => toString n | .lit (.strVal s) => toString (repr s)
  | .lit (.byteArrayVal b) => s!"bytes {b.toList}"
  | .data c [] => toString c
  | .data c as => s!"({c} {" ".intercalate (as.map Val.show)})"
  | .pap c as => s!"<{" ".intercalate (toString c :: as.map Val.show)}>"
  | .clo .. => "<fun>"

partial def LCNF.Pure.Val.show : Val → String
  | .erased => "◾" | .lit (.nat n) => toString n | .lit (.str s) => toString (repr s)
  | .lit (.byteArray b) => s!"bytes {b.toList}" | .lit _ => "lit"
  | .data c [] => toString c
  | .data c as => s!"({c} {" ".intercalate (as.map Val.show)})"
  | .pap c as => s!"<{" ".intercalate (toString c :: as.map Val.show)}>"
  | .clo .. => "<fun>"

def Run.show (f : α → String) : Run α → String
  | .timeout => "timeout" | .stuck => "stuck" | .ok v => f v

end OpSem
