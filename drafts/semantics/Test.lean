import Lean
open Lean Meta Lean.Compiler.LCNF

namespace Design

/-! ## Runs -/

/-- The outcome of a run. -/
inductive Run (α : Type) where
  | timeout
  | stuck
  | ok (a : α)

namespace Run

protected def bind : Run α → (α → Run β) → Run β
  | timeout, _ => timeout
  | stuck, _ => stuck
  | ok a, f => f a

instance : Monad Run where
  pure := ok
  bind := Run.bind

instance : Coe (Option α) (Run α) where
  coe | some a => ok a | none => stuck

instance : MonadLift Option Run where
  monadLift x := x

end Run


/-! ## Core `Expr` -/

namespace Expr

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo bs ρ b` is a function with the body `b`. The list `bs`
gives the values of the bound variables, and `ρ` gives those of the free variables. -/
inductive Val where
  | erased
  | lit (l : Literal)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (bvars : List Val) (fvars : FVarId → Option Val) (body : Expr)

inductive Decl where
  | defn (body : Expr)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

/-- The constructor of `v` and its fields, for a case distinction on the constructors `ks`. -/
def view (ks : List (Name × Nat)) : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.natVal 0) => some (``Nat.zero, [])
  | .lit (.natVal (n + 1)) => some (``Nat.succ, [.lit (.natVal n)])
  | .lit (.strVal s) => some (``String.ofByteArray, [.lit (.byteArrayVal s.toUTF8), .erased])
  | .erased => match ks with
    | [(k, n)] => some (k, List.replicate n .erased)
    | _ => none
  | _ => none

def field (i : Nat) : Val → Option Val
  | .erased => some .erased
  | .data _ vs => vs[i]?
  | _ => none

/-- The constructor or primitive `c`, applied to `args`. -/
def construct (d : Decl) (c : Name) (args : List Val) : Option Val :=
  match d with
  | .defn _ => none
  | .ctor np nf => if args.length < np + nf then some (.pap c args)
    else if args.length = np + nf then some (.data c (args.drop np)) else none
  | .prim n run => if args.length < n then some (.pap c args)
    else if args.length = n then run args else none

/-- An eliminator: the discriminant is argument `major`, and the minor premises start at argument
`minors`. `ctors` lists the constructors with their numbers of fields. -/
structure Elim where
  arity : Nat
  major : Nat
  minors : Nat
  ctors : List (Name × Nat)

structure Decls where
  decl : Name → Option Decl
  elim : Name → Option Elim

/-- `e` as an eliminator with all its arguments: discriminant, constructors, minor premises. -/
def Decls.elimApp? (Δ : Decls) (e : Expr) : Option (Expr × List (Name × Nat) × List Expr) := do
  let .const c _ := e.getAppFn | none
  let r ← Δ.elim c
  let args := e.getAppArgs.toList
  guard (args.length = r.arity)
  return (← args[r.major]?, r.ctors, (args.drop r.minors).take r.ctors.length)

variable (Δ : Decls)

mutual
def eval (fuel : Nat) (bs : List Val) (ρ : FVarId → Option Val) (e : Expr) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match Δ.elimApp? e with
  | some (major, ks, minors) => do
    let (k, vs) ← view ks (← eval n bs ρ major)
    let minor ← minors[← (ks.map (·.1)).idxOf? k]?
    applyN n (← eval n bs ρ minor) vs
  | none => match e with
    | .bvar i => bs[i]?
    | .fvar x => ρ x
    | .lit l => return .lit l
    | .lam _ _ b _ => return .clo bs ρ b
    | .sort _ | .forallE .. | .mvar _ => return .erased
    | .mdata _ e => eval n bs ρ e
    | .letE _ _ e b _ => do eval n ((← eval n bs ρ e) :: bs) ρ b
    | .proj _ i s => do field i (← eval n bs ρ s)
    | .const c _ => do
      match ← Δ.decl c with
      | .defn b => eval n [] (fun _ => none) b
      | d => construct d c []
    | .app f a => do apply n (← eval n bs ρ f) (← eval n bs ρ a)

def apply (fuel : Nat) (f a : Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match f with
  | .erased => return .erased
  | .clo bs ρ b => eval n (a :: bs) ρ b
  | .pap c as => do construct (← Δ.decl c) c (as ++ [a])
  | _ => .stuck

def applyN (fuel : Nat) (f : Val) (as : List Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match as with
  | [] => return f
  | a :: as => do applyN n (← apply n f a) as
end

end Expr

/-! ## Pure LCNF -/

namespace LCNF.Pure

deriving instance DecidableEq for FVarId

/-- The parameters and the code of a function. -/
abbrev Fn := List FVarId × Code .pure

/-- `data k vs` is the constructor `k` with the fields `vs`. `pap c vs` is a constant with too few
arguments. `clo σ b` is a function with the body `b`. -/
inductive Val where
  | erased
  | lit (l : LitValue)
  | data (k : Name) (fields : List Val)
  | pap (c : Name) (args : List Val)
  | clo (env : FVarId → Option Val) (body : Fn)

abbrev Env := FVarId → Option Val

inductive Decl where
  | defn (body : Fn)
  | ctor (numParams numFields : Nat)
  | prim (arity : Nat) (run : List Val → Option Val)

/-- The constructor of `v` and its fields, for a case distinction on the constructors `ks`. -/
def view (ks : List (Name × Nat)) : Val → Option (Name × List Val)
  | .data k vs => some (k, vs)
  | .lit (.nat 0) => some (``Nat.zero, [])
  | .lit (.nat (n + 1)) => some (``Nat.succ, [.lit (.nat n)])
  | .lit (.str s) => some (``String.ofByteArray, [.lit (.byteArray s.toUTF8), .erased])
  | .erased => match ks with
    | [(k, n)] => some (k, List.replicate n .erased)
    | _ => none
  | _ => none

def field (i : Nat) : Val → Option Val
  | .erased => some .erased
  | .data _ vs => vs[i]?
  | _ => none

/-- The constructor or primitive `c`, applied to `args`. -/
def construct (d : Decl) (c : Name) (args : List Val) : Option Val :=
  match d with
  | .defn _ => none
  | .ctor np nf => if args.length < np + nf then some (.pap c args)
    else if args.length = np + nf then some (.data c (args.drop np)) else none
  | .prim n run => if args.length < n then some (.pap c args)
    else if args.length = n then run args else none

abbrev Decls := Name → Option Decl

def Env.set (σ : Env) (x : FVarId) (v : Val) : Env := fun y => if y = x then some v else σ y

def Env.bind (σ : Env) : List FVarId → List Val → Env
  | x :: xs, v :: vs => Env.bind (Env.set σ x v) xs vs
  | _, _ => σ

def Env.arg (σ : Env) : Arg .pure → Option Val
  | .erased | .type _ => some .erased
  | .fvar x => σ x

def Env.args (σ : Env) (as : Array (Arg .pure)) : Option (List Val) := as.toList.mapM (Env.arg σ)

def paramIds (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

def altCtors (alts : List (Alt .pure)) : List (Name × Nat) :=
  alts.filterMap fun | .alt k ps _ _ => some (k, ps.size) | _ => none

/-- The alternative for the constructor `k`: its parameters and its code. -/
def altFor (k : Name) : List (Alt .pure) → Option Fn
  | [] => none
  | .alt k' ps c _ :: as => if k = k' then some (paramIds ps, c) else altFor k as
  | .default c :: _ => some ([], c)

variable (Γ : Decls)

mutual
def eval (fuel : Nat) (σ : Env) (c : Code .pure) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match c with
  | .let d k => do eval n (Env.set σ d.fvarId (← evalLet n σ d.value)) k
  | .fun (.mk f _ ps _ b) k | .jp (.mk f _ ps _ b) k => eval n (Env.set σ f (.clo σ (paramIds ps, b))) k
  | .jmp j as => do
    let .clo σ' (ps, b) ← σ j | .stuck
    let vs ← Env.args σ as
    if vs.length = ps.length then eval n (Env.bind σ' ps vs) b else .stuck
  | .cases (.mk _ _ x alts) => do
    let (k, vs) ← view (altCtors alts.toList) (← σ x)
    let (ps, b) ← altFor k alts.toList
    eval n (Env.bind σ ps vs) b
  | .return x => σ x
  | .unreach _ => .stuck

def evalLet (fuel : Nat) (σ : Env) (e : LetValue .pure) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match e with
  | .erased => return .erased
  | .lit l => return .lit l
  | .proj _ i x => do field i (← σ x)
  | .fvar f as => do applyN n (← σ f) (← Env.args σ as)
  | .const c _ as => do applyN n (← const n c) (← Env.args σ as)

def const (fuel : Nat) (c : Name) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  do match ← Γ c with
  | .defn ([], b) => eval n (fun _ => none) b
  | .defn f => return .clo (fun _ => none) f
  | d => construct d c []

/-- Application to one argument. A function runs when it receives its last parameter. -/
def apply (fuel : Nat) (f a : Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match f with
  | .erased => return .erased
  | .clo σ ([p], b) => eval n (Env.set σ p a) b
  | .clo σ (p :: ps, b) => return .clo (Env.set σ p a) (ps, b)
  | .pap c as => do construct (← Γ c) c (as ++ [a])
  | _ => .stuck

def applyN (fuel : Nat) (f : Val) (as : List Val) : Run Val :=
  match fuel with
  | 0 => .timeout
  | n + 1 =>
  match as with
  | [] => return f
  | a :: as => do applyN n (← apply n f a) as
end

end LCNF.Pure

/-! ## The pass `toLCNF` -/

namespace ToLCNF

def litValue : Literal → LitValue
  | .natVal n => .nat n
  | .strVal s => .str s
  | .byteArrayVal b => .byteArray b

/-- `Agree v w`: `v` and `w` are the same data. Functions agree with all functions. -/
inductive Agree : Expr.Val → LCNF.Pure.Val → Prop where
  | erased : Agree .erased .erased
  | lit : Agree (.lit l) (.lit (litValue l))
  | data : (h : vs.length = ws.length) → (∀ (i : Nat) (_ : i < vs.length), Agree vs[i] ws[i]) →
      Agree (.data k vs) (.data k ws)
  | fn : v matches .clo .. | .pap .. → w matches .clo .. | .pap .. → Agree v w

/-- No run of the program `c` is stuck. -/
def _root_.Design.Expr.Safe (Δ : Expr.Decls) (c : Name) : Prop :=
  ∀ n, Expr.eval Δ n [] (fun _ => none) (.const c []) ≠ .stuck

/-- The LCNF program `c` in `Γ` refines the program `c` in `Δ`. -/
def Refines (Δ : Expr.Decls) (Γ : LCNF.Pure.Decls) (c : Name) : Prop :=
  Expr.Safe Δ c ∧ ∀ n v, Expr.eval Δ n [] (fun _ => none) (.const c []) = .ok v →
    ∃ m w, LCNF.Pure.const Γ m c = .ok w ∧ Agree v w

end ToLCNF


namespace Run
def Le (x y : Run α) : Prop := x = .timeout ∨ x = y
theorem Le.refl {x : Run α} : Le x x := .inr rfl
theorem Le.bind {x y : Run α} {f g : α → Run β} (h : Le x y) (h' : ∀ a, Le (f a) (g a)) :
    Le (x >>= f) (y >>= g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases x with
    | ok a => exact h' a
    | _ => exact .refl
end Run

open Run in
theorem Expr.mono (Δ : Expr.Decls) : ∀ n, (∀ bs ρ e, Le (eval Δ n bs ρ e) (eval Δ (n + 1) bs ρ e)) ∧
    (∀ f a, Le (apply Δ n f a) (apply Δ (n + 1) f a)) ∧
    (∀ f as, Le (applyN Δ n f as) (applyN Δ (n + 1) f as)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨fun bs ρ e => ?_, fun f a => ?_, fun f as => ?_⟩
    · rw [eval.eq_def, eval.eq_def Δ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₁ .. | exact h₂ .. | exact h₃ .. | refine Le.bind ?_ ?_ | intro _ | split
    · rw [apply.eq_def, apply.eq_def Δ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₁ .. | refine Le.bind ?_ ?_ | intro _ | split
    · rw [applyN.eq_def, applyN.eq_def Δ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₂ .. | exact h₃ .. | refine Le.bind ?_ ?_ | intro _ | split
#print axioms Expr.mono

open Run in
theorem LCNF.Pure.mono (Γ : LCNF.Pure.Decls) : ∀ n, (∀ σ c, Le (eval Γ n σ c) (eval Γ (n + 1) σ c)) ∧
    (∀ σ e, Le (evalLet Γ n σ e) (evalLet Γ (n + 1) σ e)) ∧ (∀ c, Le (const Γ n c) (const Γ (n + 1) c)) ∧
    (∀ f a, Le (apply Γ n f a) (apply Γ (n + 1) f a)) ∧
    (∀ f as, Le (applyN Γ n f as) (applyN Γ (n + 1) f as)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih
    refine ⟨fun σ c => ?_, fun σ e => ?_, fun c => ?_, fun f a => ?_, fun f as => ?_⟩
    · rw [eval.eq_def, eval.eq_def Γ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₁ .. | exact h₂ .. | refine Le.bind ?_ ?_ | intro _ | split
    · rw [evalLet.eq_def, evalLet.eq_def Γ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₃ .. | exact h₅ .. | refine Le.bind ?_ ?_ | intro _ | split
    · rw [const.eq_def, const.eq_def Γ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₁ .. | refine Le.bind ?_ ?_ | intro _ | split
    · rw [apply.eq_def, apply.eq_def Γ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₁ .. | refine Le.bind ?_ ?_ | intro _ | split
    · rw [applyN.eq_def, applyN.eq_def Γ (n + 1 + 1)]; dsimp only
      repeat' first | exact .refl | exact h₄ .. | exact h₅ .. | refine Le.bind ?_ ?_ | intro _ | split
#print axioms LCNF.Pure.mono

/-- `f x`, and the program `f := fun x => f x`. -/
def fx : Expr := .app (.const `f []) (.bvar 0)
def Δf : Expr.Decls where
  decl c := if c = `f then some (.defn (.lam `x (.sort 0) fx .default)) else none
  elim _ := none

theorem fx_timeout : ∀ n bs ρ, Expr.eval Δf n (v :: bs) ρ fx = .timeout
  | 0, _, _ | 1, _, _ | 2, _, _ => rfl
  | n + 3, _, _ => fx_timeout (n + 1) [] (fun _ => none)
#print axioms fx_timeout
/-! ## Frontend: from Lean constants to declarations -/

/-- The rewrites that `toLCNF` applies to an application of the constant `c`: matchers and other
derived eliminators unfold, `@[csimp]` lemmas replace, `@[macro_inline]` definitions unfold. -/
def rewriteHead? (c : Name) (us : List Level) (as : Array Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let unfold := return some ((← getConstInfo c).instantiateValueLevelParams! us |>.beta as)
  if let some c' := Compiler.isUnsafeRecName? c then return some (mkAppN (.const c' us) as)
  if isMatcherCore env c || isMatcherLikeCore env c then return ← unfold
  if isCasesOnLike env c && !isCasesOnRecursor env c then return ← unfold
  if let some f ← Compiler.CSimp.replaceConstant? env (.const c us) then return some (mkAppN f as)
  if Compiler.hasMacroInlineAttribute env c then return ← unfold
  return none

/-- The `cases` declaration of a `casesOn` or of a recursor without recursive occurrences. -/
def elim? (c : Name) : MetaM (Option Expr.Elim) := do
  if isCasesOnRecursor (← getEnv) c then
    let .inductInfo iv ← getConstInfo c.getPrefix | return none
    let m := iv.numParams + 1 + iv.numIndices
    return some ⟨m + 1 + iv.ctors.length, m, m + 1, ← fields iv.ctors⟩
  let some (.recInfo rv) := (← getEnv).find? c | return none
  let .inductInfo iv ← getConstInfo rv.getMajorInduct | return none
  if iv.isRec then return none
  return some ⟨rv.getMajorIdx + 1, rv.getMajorIdx, rv.numParams + 1, ← fields iv.ctors⟩
where fields ks := ks.mapM fun k => do
  let .ctorInfo cv ← getConstInfo k | throwError "{k}"
  return (k, cv.numFields)

/-- The program that `toLCNF` compiles for `e`: types and proofs are `◾`, head constants are
rewritten, and each `cases` has all its arguments. -/
partial def prep (e : Expr) : MetaM Expr := do
  if e matches .sort _ | .forallE .. then return .mvar ⟨.anonymous⟩
  let t ← inferType e
  if (← isProp t) || (← isTypeFormerType t) then return .mvar ⟨.anonymous⟩
  if let .const c us := e.getAppFn then
    let as := e.getAppArgs
    if let some e ← rewriteHead? c us as then return ← prep e
    if let some { arity := n, .. } ← elim? c then
      if as.size < n then return ← prep (← forallBoundedTelescope t (n - as.size) fun xs _ =>
        mkLambdaFVars xs (mkAppN e xs))
  match e with
  | .app f a => return .app (← prep' f) (← prep a)
  | .lam n t b bi => withLocalDecl n bi t fun x => return .lam n t ((← prep (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nd => withLetDecl n t v fun x => return .letE n t (← prep v) ((← prep (b.instantiate1 x)).abstract #[x]) nd
  | .mdata m e => return .mdata m (← prep e)
  | .proj S i e => return .proj S i (← prep e)
  | e => return e
where
  /-- The function part of an application whose head is final. -/
  prep' : Expr → MetaM Expr
    | .app f a => return .app (← prep' f) (← prep a)
    | .const c us => return .const c us
    | f => prep f

/-- What the declarations of both languages have in common. -/
structure Lang (V D B : Type) where
  erased : V
  nat : Nat → V
  nat? : V → Option Nat
  data : Name → List V → V
  field : Nat → V → Option V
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
   (``Nat.decEq, dec (· == ·)), (``Nat.decLt, dec Nat.blt), (``Nat.decLe, dec Nat.ble),
   (``Quot.mk, L.ctor 2 1), (``lcUnreachable, L.prim 0 fun _ => none),
   (``Quot.lcInv, L.prim 3 fun | [_, _, q] => L.field 0 q | _ => none)]

/-- `fun α r β f h q => f (Quot.lcInv q)`. -/
def quotLift : Expr :=
  (List.range 6).foldl (init := .app (.bvar 2) (mkApp3 (.const ``Quot.lcInv []) (.bvar 5) (.bvar 4) (.bvar 0)))
    fun b _ => .lam `x (.mvar ⟨.anonymous⟩) b .default

/-- The declaration of `c`, where `body` gives the declaration of an ordinary definition. -/
def declOf (L : Lang V D B) (body : Name → MetaM (Option B)) (c : Name) : MetaM (Option D) := do
  if let some d := (prims L).lookup c then return some d
  let env ← getEnv
  if (← elim? c).isSome then return none
  if let some c' := (Compiler.getImplementedBy? env c).filter fun c' => c' != c ++ `_override && c' != c ++ `_impl then
    return some (L.defn (L.alias c'))
  if isExtern env c || hasInitAttr env c then return none
  match env.find? c with
  | some (.ctorInfo cv) => return some (L.ctor cv.numParams cv.numFields)
  | some (.quotInfo { kind := .lift, .. }) => return some (L.defn L.quotLift)
  | some (.defnInfo _) | some (.opaqueInfo _) => return (← body c).map L.defn
  | _ => return none

def sourceBody (c : Name) : MetaM (Option Expr) := do
  let some ci ← CompilerM.run (getDeclInfo? c) | return none
  let some v := ci.value? (allowOpaque := true) | return none
  return some (← prep (← lambdaTelescope v fun xs b => do mkLambdaFVars xs (← etaExpand b)))

def lcnfBody (c : Name) : MetaM (Option LCNF.Pure.Fn) := do
  let d ← CompilerM.run (toDecl c)
  let .code b := d.value | return none
  return some (LCNF.Pure.paramIds d.params, b)

partial def codeConsts (s : NameSet) : Code .pure → NameSet
  | .let d k => codeConsts (match d.value with | .const c .. => s.insert c | _ => s) k
  | .fun (.mk _ _ _ _ b) k | .jp (.mk _ _ _ _ b) k => codeConsts (codeConsts s b) k
  | .cases (.mk _ _ _ alts) => alts.foldl (init := s) fun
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
  field := field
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
  field := field
  defn := .defn
  ctor := .ctor
  prim := .prim
  alias c := ([], .let ⟨⟨`r⟩, `r, .sort 0, .const c [] #[]⟩ (.return ⟨`r⟩))
  quotLift := ([], .unreach (.sort 0))
  uses | .defn f => (codeConsts {} f.2).toList | _ => []

/-- Evaluates the constant `c` in both languages. -/
def runBoth (c : Name) : MetaM (Run Expr.Val × Run LCNF.Pure.Val) := do
  let roots := [c, ``true, ``false, ``Decidable.intro]
  let Δ ← reach Expr.lang sourceBody roots
  let mut es : NameMap Expr.Elim := {}
  for c in Δ.toList.flatMap fun (_, d) => Expr.lang.uses d do
    if let some e ← elim? c then es := es.insert c e
  let Γ ← reach LCNF.Pure.lang lcnfBody roots
  return (Expr.eval ⟨Δ.find?, es.find?⟩ 10000 [] (fun _ => none) (.const c []), LCNF.Pure.const Γ.find? 10000 c)

partial def Expr.Val.show : Val → String
  | .erased => "◾" | .lit (.natVal n) => toString n | .lit (.strVal s) => toString (repr s) | .lit _ => "lit"
  | .data c [] | .pap c [] => toString c
  | .data c as | .pap c as => s!"({c} {" ".intercalate (as.map Val.show)})"
  | .clo .. => "<fun>"

partial def LCNF.Pure.Val.show : Val → String
  | .erased => "◾" | .lit (.nat n) => toString n | .lit (.str s) => toString (repr s) | .lit _ => "lit"
  | .data c [] | .pap c [] => toString c
  | .data c as | .pap c as => s!"({c} {" ".intercalate (as.map Val.show)})"
  | .clo .. => "<fun>"

def Run.show (f : α → String) : Run α → String
  | .timeout => "timeout" | .stuck => "stuck" | .ok v => f v

elab "#both " c:ident : command => Elab.Command.liftTermElabM do
  let (v, w) ← runBoth (← realizeGlobalConstNoOverload c)
  logInfo m!"{v.show (·.show)} | {w.show (·.show)}"

end Design

/-! ## Programs -/

namespace Design.Examples

def v (n : Nat) : FVarId := ⟨.num `x n⟩
def l (n : Nat) (e : LetValue .pure) : LetDecl .pure := ⟨v n, `x, .sort 0, e⟩

/-- `jp x₁ x₂ := (let x₃ := Pair x₂ x₂; return x₃); let x₄ := 3; jmp x₁ x₄` -/
def joined : Code .pure :=
  .jp (.mk (v 1) `j #[⟨v 2, `x, .sort 0, false⟩] (.sort 0)
    (.let (l 3 (.const `Pair [] #[.fvar (v 2), .fvar (v 2)])) (.return (v 3)))) <|
  .let (l 4 (.lit (.nat 3))) <| .jmp (v 1) #[.fvar (v 4)]

example : LCNF.Pure.eval (fun c => if c = `Pair then some (.ctor 0 2) else none) (n + 9) (fun _ => none) joined =
    .ok (.data `Pair [.lit (.nat 3), .lit (.nat 3)]) := rfl

example : Expr.apply Δ (n + 1) .erased a = .ok .erased := rfl
example : Expr.apply Δ (n + 1) (.lit (.natVal 3)) a = .stuck := rfl

inductive Col3 | r | g | b
partial def spin (n : Nat) : Nat := spin (n + 1)
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
def t1 := fib 10
/-- info: 55 | 55 -/
#guard_msgs in
#both t1
def sel (b : Bool) (f g : Nat → Nat) : Nat → Nat := match b with | true => f | false => g
def t2 := sel true (· + 1) (fun _ => 0) 3
/-- info: 4 | 4 -/
#guard_msgs in
#both t2
def add3 (a b c : Nat) := a + b + c
def t3 := ([1, 2].map (add3 10 20)).foldl (· + ·) 0
/-- info: 63 | 63 -/
#guard_msgs in
#both t3
def usesHyp (p : Nat × Nat) (_ : p.1 = 1 ∧ True) : Nat := p.2
def t4 := usesHyp (1, 5) ⟨rfl, trivial⟩
/-- info: 5 | 5 -/
#guard_msgs in
#both t4
def jn (b : Bool) (n : Nat) : Nat := let x := if b then n + 1 else n * 2; x + x
def t5 := jn false 4
/-- info: 16 | 16 -/
#guard_msgs in
#both t5
partial def count (n : Nat) : Nat := if n = 0 then 0 else count (n - 1) + 1
def t6 := count 5
/-- info: 5 | 5 -/
#guard_msgs in
#both t6
def pick (c : Col3) : Nat := match c with | .r => spin 0 | _ => 3
def t7 := pick .g
/-- info: 3 | 3 -/
#guard_msgs in
#both t7
theorem two (n : Nat) : n = n := rfl
theorem exx : ∃ n : Nat, n = 1 := ⟨1, rfl⟩
def useP (n : Nat) (_ : ∃ k : Nat, k = k) : Nat := n
def t8 := useP 3 ⟨_, two (Classical.choose exx)⟩
/-- info: 3 | 3 -/
#guard_msgs in
#both t8
initialize seven : Nat ← pure 7
def t9 := seven
/-- info: stuck | stuck -/
#guard_msgs in
#both t9
inductive N where | z | s (n : N)
def t10 : Nat := N.noConfusion (rfl : N.s .z = N.s .z) (fun _ => 7)
/-- info: 7 | 7 -/
#guard_msgs in
#both t10
def t11 : Nat := @Nat.noConfusion Nat 3 3 rfl (fun _ => 7)
/-- info: 7 | 7 -/
#guard_msgs in
#both t11
def t12 : Nat := Col3.noConfusion (rfl : Col3.r = Col3.r) 7
/-- info: 7 | 7 -/
#guard_msgs in
#both t12
def t13 := Quot.lift (fun n : Nat => n + 1) (fun _ _ h => congrArg (· + 1) h) (Quot.mk (fun (a b : Nat) => a = b) 3)
/-- info: 4 | 4 -/
#guard_msgs in
#both t13
def t14 := (cast (rfl : Nat = Nat) 5)
/-- info: 5 | 5 -/
#guard_msgs in
#both t14
def t15 := Id.run do
  let mut s := 0
  for i in [1, 2, 3] do s := s + i
  return s
/-- info: 6 | 6 -/
#guard_msgs in
#both t15
def esc : List (Bool → Bool → Bool) := [@Bool.casesOn (fun _ => Bool) true]
def t16 := match esc with | f :: _ => f false true | [] => false
/-- info: Bool.true | Bool.true -/
#guard_msgs in
#both t16
def h.{u} {α : Sort u} (_ : α) (b : Bool) : Nat := match b with | true => 1 | false => 2
def t17 := h trivial true
/-- info: 1 | 1 -/
#guard_msgs in
#both t17
def pu (x : PUnit.{0}) : Nat := match x with | .unit => 3
def t18 := pu ⟨⟩
/-- info: 3 | 3 -/
#guard_msgs in
#both t18
def t19 := (⟨5, by decide⟩ : {n : Nat // n < 6}).val + (3, 4).2
/-- info: 9 | 9 -/
#guard_msgs in
#both t19
mutual
def ev : Nat → Bool | 0 => true | n+1 => od n
def od : Nat → Bool | 0 => false | n+1 => ev n
end
def t20 := ev 5
/-- info: Bool.false | Bool.false -/
#guard_msgs in
#both t20


def u1 : Nat := String.casesOn (motive := fun _ => Nat) "a" (fun _ _ => 42)
/-- info: 42 | 42 -/
#guard_msgs in
#both u1
@[macro_inline] def mi (b : Bool) (n : Nat) : Nat := if b then n else 0
def mc (b : Bool) (n : Nat) : Nat := if b then n else 0
@[csimp] theorem mi_mc : @mi = @mc := rfl
def u2 := mi false 3 + mi true 4
/-- info: 4 | 4 -/
#guard_msgs in
#both u2
def realAdd (a b : Nat) := a + b
@[implemented_by realAdd] axiom axAdd : Nat → Nat → Nat
def u3 := axAdd 2 3 + 1
/-- info: 6 | 6 -/
#guard_msgs in
#both u3
def u4 := if Col3.r.ctorIdx = Col3.g.ctorIdx then 1 else 2
/-- info: 2 | 2 -/
#guard_msgs in
#both u4
def u5 := b"AB"
/-- info: lit | lit -/
#guard_msgs in
#both u5
opaque unknown : Nat → Nat → Nat
@[extern "nope"] opaque ext : Nat → Nat → Nat
def mkTy (_ : Nat) : Type := Nat
def u6 : Nat := let _t : Type := mkTy (ext 1 2); 42
/-- info: 42 | 42 -/
#guard_msgs in
#both u6
def u7 : Nat := @Eq.rec Nat (ext 1 2) (fun _ _ => Nat) 42 (ext 1 2) rfl
/-- info: 42 | 42 -/
#guard_msgs in
#both u7
@[noinline] def ignoreFn (_ : Nat → Nat) : Nat := 42
def u8 : Nat := let f : Nat → Nat := Bool.casesOn true (fun y => y) (let z := ext 1 2; fun y => z + y); ignoreFn f
/-- info: stuck | 42 -/
#guard_msgs in
#both u8
def dv := spin 0
/-- info: timeout | timeout -/
#guard_msgs in
#both dv
end Design.Examples
