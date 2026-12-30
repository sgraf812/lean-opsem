import OpSem.LCNF.Eval
import OpSem.BigStep.Rel
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

abbrev LArg := Lean.Compiler.LCNF.Arg .pure

def LArg.vars : LArg → List FVarId
  | .fvar x => [x]
  | _ => []

/-- How code delivers the value of the source term that it translates. -/
inductive Cont where
  | ret
  | jmp (j : FVarId)
  | app (ys : List FVarId)

def Cont.vars : Cont → List FVarId
  | .ret => []
  | .jmp j => [j]
  | .app ys => ys

inductive Deliver : Cont → FVarId → Code .pure → Prop
  | ret : Deliver .ret x (.return x)
  | jmp : Deliver (.jmp j) x (.jmp j #[.fvar x])
  | app : Deliver (.app ys) x (.let ⟨r, n, t, .fvar x (ys.map .fvar).toArray⟩ (.return r))

/-- The head of an application in LCNF. -/
inductive Head where
  | const (c : Name) (us : List Level)
  | fvar (x : FVarId)

def Head.vars : Head → List FVarId
  | .const .. => []
  | .fvar x => [x]

def Head.value : Head → List LArg → LetValue .pure
  | .const c us, as => .const c us as.toArray
  | .fvar x, as => .fvar x as.toArray

def ids (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

def Fresh (L ps : List FVarId) : Prop := ps.Nodup ∧ ∀ p ∈ ps, p ∉ L

def bvars (n : Nat) : List Expr := (List.range n).reverse.map .bvar

inductive Callable : CDecl → Prop
  | defn : Callable (.defn ps n v)
  | ctor : Callable (.ctor np nf)
  | prim : Callable (.prim n run)

variable (Δ : Name → Option CDecl) (R : Expr → Prop)

inductive IsFun : Expr → Prop
  | lam : IsFun (.lam n t b bi)
  | const : v.getAppFn = .const c us → Δ c = some d →
      (∀ np nf, d = .ctor np nf → (Model.getAppArgs v).length < np + nf) → IsFun v

/-- `v` is a function, and so is each result that the program obtains when it applies `v` to fewer
than `n` arguments. -/
def Funs : Nat → Expr → Prop
  | 0, _ => True
  | n + 1, v => IsFun Δ v ∧
      ∀ f a v', R (.app f a) → Eval Δ f v → Eval Δ (.app f a) v' → Funs n v'

def FunValued (n : Nat) (e : Expr) : Prop :=
  ∀ vs v, R (Model.instantiate e vs) → Eval Δ (Model.instantiate e vs) v → Funs Δ R n v

/-- The program never obtains a value for `e`. -/
def Unreachable (e : Expr) : Prop :=
  ∀ vs v, R (Model.instantiate e vs) → ¬ Eval Δ (Model.instantiate e vs) v

mutual
/-- `TrArg L xs e x k c`: the code `c` computes `e`, stores its value in `x` and continues with `k`.
`xs` holds the LCNF argument for each source variable. `c` binds no variable of `L` before `k`.
`R` holds of the closed terms that the program evaluates. -/
inductive TrArg : List FVarId → List LArg → Expr → LArg → Code .pure → Code .pure → Prop
  | bvar : xs[i]? = some x → TrArg L xs (.bvar i) x k k
  | erased : TrArg L xs ◾ .erased k k
  | type : TrArg L xs ◾ (.type t) k k
  | erasedVar : x ∉ L → TrArg L xs ◾ (.fvar x) k (.let ⟨x, n, t, .erased⟩ k)
  | nat : x ∉ L → TrArg L xs (.lit (.natVal m)) (.fvar x) k (.let ⟨x, n, t, .lit (.nat m)⟩ k)
  | str : x ∉ L → TrArg L xs (.lit (.strVal m)) (.fvar x) k (.let ⟨x, n, t, .lit (.str m)⟩ k)
  | app : x ∉ L → TrFn L xs e h as (.let ⟨x, n, t, h.value as⟩ k) c → TrArg L xs e (.fvar x) k c
  | proj : x ∉ L → TrArg L xs e (.fvar y) (.let ⟨x, n, t, .proj S i y⟩ k) c →
      TrArg L xs (.proj S i e) (.fvar x) k c
  | lam : x ∉ L → Fresh L (ids ps) → ts.length = ps.size → ts ≠ [] →
      TrCode (ids ps ++ L) ((ids ps).reverse.map .fvar ++ xs) b .ret cb →
      TrArg L xs (Model.lams ts b) (.fvar x) k (.fun (.mk x n ps t cb) k)
  | letE : TrArg L xs v y k' c → TrArg (y.vars ++ L) (y :: xs) b x k k' →
      TrArg L xs (.letE n t v b nd) x k c
  | mdata : TrArg L xs e x k c → TrArg L xs (.mdata m e) x k c
  | casesFun : x ∉ L → Fresh L (ids ps) → ids ps ≠ [] → FunValued Δ R (ids ps).length e →
      TrCode (ids ps ++ L) xs e (.app (ids ps)) cb →
      TrArg L xs e (.fvar x) k (.fun (.mk x n ps t cb) k)
  | casesJp : y ∉ L → j ∉ L → TrCode (j :: L) xs e (.jmp j) cb →
      TrArg L xs e (.fvar y) k (.jp (.mk j n #[⟨y, m, t, b⟩] t' k) cb)
  | unreach : Unreachable Δ R e → TrArg L xs e x k (.unreach t)

/-- `TrFn L xs e h as k c`: the code `c` computes the arguments `as` such that `h` applied to `as`
represents `e`, and continues with `k`. -/
inductive TrFn : List FVarId → List LArg → Expr → Head → List LArg → Code .pure → Code .pure → Prop
  | const : Δ c = some d → Callable d → TrFn L xs (.const c us) (.const c us') [] k k
  | fvar : TrArg L xs f (.fvar y) k c → TrFn L xs f (.fvar y) [] k c
  | app : TrFn L xs f h as k' c → TrArg (h.vars ++ as.flatMap LArg.vars ++ L) xs a x k k' →
      TrFn L xs (.app f a) h (as ++ [x]) k c

/-- `TrCode L xs e J c`: the code `c` computes `e` and delivers its value through `J`. -/
inductive TrCode : List FVarId → List LArg → Expr → Cont → Code .pure → Prop
  | deliver : TrArg L xs e (.fvar x) k c → Deliver J x k → TrCode L xs e J c
  | letE : TrArg L xs v y k' c → TrCode (y.vars ++ L) (y :: xs) b J k' →
      TrCode L xs (.letE n t v b nd) J c
  | mdata : TrCode L xs e J c → TrCode L xs (.mdata m e) J c
  | cases : Δ c = some (.cases np ni ks) → pre.length = np + 1 + ni →
      TrArg L xs major (.fvar x) (.cases (.mk T ty x alts)) code →
      TrAlts L xs J alts.toList ks minors →
      TrCode L xs (Model.mkAppN (.const c us) (pre ++ major :: minors)) J code
  | casesErased : Δ c = some (.cases np ni [(k, nf)]) → pre.length = np + 1 + ni →
      TrMinor L xs J minor (List.replicate nf .erased) code →
      TrCode L xs (Model.mkAppN (.const c us) (pre ++ [◾, minor])) J code
  | unreach : Unreachable Δ R e → TrCode L xs e J (.unreach t)

inductive TrAlts : List FVarId → List LArg → Cont → List (Alt .pure) → List (Name × Nat) →
    List Expr → Prop
  | nil : TrAlts L xs J [] [] []
  | cons : (ids ps).length = nf → Fresh L (ids ps) →
      TrMinor (ids ps ++ L) xs J minor ((ids ps).map .fvar) c → TrAlts L xs J alts ks minors →
      TrAlts L xs J (.alt k ps c h :: alts) ((k, nf) :: ks) (minor :: minors)

/-- `TrMinor L xs J m as c`: the code `c` computes `m` applied to `as`. -/
inductive TrMinor : List FVarId → List LArg → Cont → Expr → List LArg → Code .pure → Prop
  | lam : ts.length = as.length → TrCode L (as.reverse ++ xs) b J c → TrMinor L xs J (Model.lams ts b) as c
  | eta : TrCode L (as.reverse ++ xs)
        (Model.mkAppN (Model.liftLooseBVars 0 as.length m) (bvars as.length)) J c →
      TrMinor L xs J m as c
end

end OpSem.LCNF
