import OpSem.Syntax.CDecl
import OpSem.Syntax.Model
open Lean

namespace OpSem

section Erasure

/-- `Er e e'` says that `e'` is `e` with some subterms replaced by `◾`. -/
inductive Er : Expr → Expr → Prop
  | erased : Er e ◾
  | bvar : Er (.bvar i) (.bvar i)
  | fvar : Er (.fvar x) (.fvar x)
  | mvar : Er (.mvar m) (.mvar m)
  | sort : Er (.sort u) (.sort u)
  | const : Er (.const c us) (.const c us)
  | lit : Er (.lit l) (.lit l)
  | app : Er f f' → Er a a' → Er (.app f a) (.app f' a')
  | lam : Er t t' → Er b b' → Er (.lam n t b bi) (.lam n t' b' bi)
  | forallE : Er t t' → Er b b' → Er (.forallE n t b bi) (.forallE n t' b' bi)
  | letE : Er t t' → Er v v' → Er b b' →
      Er (.letE n t v b nd) (.letE n t' v' b' nd)
  | mdata : Er e e' → Er (.mdata m e) (.mdata m' e')
  | proj : Er e e' → Er (.proj S i e) (.proj S i e')

inductive Ers : List Expr → List Expr → Prop
  | nil : Ers [] []
  | cons : Er a a' → Ers as as' → Ers (a :: as) (a' :: as')

structure PrimEr (run : List Expr → Option Expr) : Prop where
  agree : Ers as as' → run as = some v → run as' = some v' → Er v v'
  defined : Ers as as' → run as = some v → (∃ v', run as' = some v') ∨ ◾ ∈ as'

inductive ErD : CDecl → CDecl → Prop
  | erased : ErD .erased .erased
  | neutral : ErD .neutral .neutral
  | defn : (∀ us, Er (Model.instantiateLevelParams ps us v)
      (Model.instantiateLevelParams ps us v')) → ErD (.defn ps n v) (.defn ps n v')
  | ctor : ErD (.ctor np nf) (.ctor np nf)
  | cases : ErD (.cases np ni cs) (.cases np ni cs)
  | prim : PrimEr run → ErD (.prim n run) (.prim n run)

def ErΔ (Δ Δ' : Name → Option CDecl) : Prop :=
  ∀ c d d', Δ c = some d → Δ' c = some d' → ErD d d'

theorem Er.refl : ∀ e, Er e e
  | .bvar _ => .bvar
  | .fvar _ => .fvar
  | .mvar _ => .mvar
  | .sort _ => .sort
  | .const .. => .const
  | .lit _ => .lit
  | .app f a => .app (Er.refl f) (Er.refl a)
  | .lam _ t b _ => .lam (Er.refl t) (Er.refl b)
  | .forallE _ t b _ => .forallE (Er.refl t) (Er.refl b)
  | .letE _ t v b _ => .letE (Er.refl t) (Er.refl v) (Er.refl b)
  | .mdata _ e => .mdata (Er.refl e)
  | .proj _ _ e => .proj (Er.refl e)

theorem Ers.refl : ∀ as, Ers as as
  | [] => .nil
  | a :: as => .cons (Er.refl a) (Ers.refl as)

theorem Er.instantiateLevelParams (h : Er e e') :
    Er (Model.instantiateLevelParams ps us e)
      (Model.instantiateLevelParams ps us e') := by
  induction h with
  | erased => exact .erased
  | bvar => exact .bvar
  | fvar => exact .fvar
  | mvar => exact .mvar
  | sort => exact .sort
  | const => exact .const
  | lit => exact .lit
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | mdata _ ih => exact .mdata ih
  | proj _ ih => exact .proj ih

theorem Ers.length_eq (h : Ers as as') : as.length = as'.length := by
  induction h <;> simp_all

theorem Ers.getElem? (h : Ers as as') (i : Nat) :
    (as[i]? = none ∧ as'[i]? = none) ∨ ∃ a a', as[i]? = some a ∧ as'[i]? = some a' ∧ Er a a' := by
  induction h generalizing i with
  | nil => simp
  | cons ha _ ih => cases i <;> simp_all

theorem Ers.get {i : Nat} (h : Ers as as') (h₁ : as[i]? = some a) (h₂ : as'[i]? = some a') : Er a a' := by
  rcases h.getElem? i with ⟨h₃, _⟩ | ⟨b, b', h₃, h₄, h₅⟩
  · simp_all
  · simp_all

theorem Ers.append (h₁ : Ers as as') (h₂ : Ers bs bs') : Ers (as ++ bs) (as' ++ bs') := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

theorem Ers.drop (h : Ers as as') : Ers (as.drop n) (as'.drop n) := by
  induction h generalizing n with
  | nil => simp [Ers.nil]
  | cons ha _ ih => cases n <;> simp [Ers.cons ha ‹_›, ih]

theorem Ers.replicate_of (h : as.length = n) : Ers as (List.replicate n ◾) := by
  subst h
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons .erased ih

theorem Er.lift (h : Er e e') :
    Er (Model.liftLooseBVars s d e) (Model.liftLooseBVars s d e') := by
  induction h generalizing s with
  | erased => exact .erased
  | bvar => simp only [Model.liftLooseBVars]; split <;> exact .bvar
  | fvar => exact .fvar
  | mvar => exact .mvar
  | sort => exact .sort
  | const => exact .const
  | lit => exact .lit
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | mdata _ ih => exact .mdata ih
  | proj _ ih => exact .proj ih

theorem Er.instantiateAt (h : Er e e') (ha : Er a a') :
    Er (Model.instantiateAt [a] k e) (Model.instantiateAt [a'] k e') := by
  induction h generalizing k with
  | erased => exact .erased
  | @bvar i =>
    simp only [Model.instantiateAt]
    split
    · exact .bvar
    · cases i - k with
      | zero => exact ha.lift
      | succ => exact .bvar
  | fvar => exact .fvar
  | mvar => exact .mvar
  | sort => exact .sort
  | const => exact .const
  | lit => exact .lit
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | mdata _ ih => exact .mdata ih
  | proj _ ih => exact .proj ih

theorem Er.instantiate1 (hb : Er b b') (ha : Er a a') :
    Er (Model.instantiate1 b a) (Model.instantiate1 b' a') := Er.instantiateAt hb ha

theorem Er.mkAppN (hf : Er f f') (h : Ers as as') : Er (Model.mkAppN f as) (Model.mkAppN f' as') := by
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

theorem Er.spine (h : Er e e') (he : e.getAppFn = .const c us) :
    e'.getAppFn = ◾ ∨
      (e'.getAppFn = .const c us ∧ Ers (Model.getAppArgs e) (Model.getAppArgs e')) := by
  induction h with
  | erased => exact .inl rfl
  | const => simp_all [Expr.getAppFn, Model.getAppArgs, Ers.nil]
  | app _ ha ih _ =>
    rcases ih (by simpa [Expr.getAppFn] using he) with h | ⟨h, hs⟩
    · exact .inl (by simpa [Expr.getAppFn] using h)
    · exact .inr ⟨by simpa [Expr.getAppFn] using h, hs.append (.cons ha .nil)⟩
  | _ => simp [Expr.getAppFn] at he

theorem Er.ofErased (h : Er ◾ e') : e' = ◾ := by
  cases h <;> rfl

theorem Er.lit_left (h : Er (.lit l) e') : e' = ◾ ∨ e' = .lit l := by
  cases h <;> simp

theorem Er.lit_right (h : Er e (.lit l)) : e = .lit l := by
  cases h; rfl

theorem Ers.get_left {i : Nat} (h : Ers as as') (ha : as[i]? = some a) :
    ∃ a', as'[i]? = some a' ∧ Er a a' := by
  rcases h.getElem? i with ⟨h₁, _⟩ | ⟨b, b', h₁, h₂, h₃⟩
  · simp [h₁] at ha
  · rw [h₁] at ha; cases ha; exact ⟨b', h₂, h₃⟩

theorem ErD.strictAt (h : ErD d d') : d.strictAt i = d'.strictAt i := by
  cases h <;> rfl

theorem ErD.valueAt (h : ErD d d') : d.valueAt i = d'.valueAt i := by
  cases h <;> rfl

end Erasure

end OpSem
