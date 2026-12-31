module

public import OpSem.LCNF.Pure.Val
public import OpSem.Relation.Steps

open Lean Lean.Compiler.LCNF Relation

@[expose] public section

namespace OpSem

namespace LCNF.Pure

variable (Γ : Decls)

/-- What remains to do with a returned value. `arg v` waits for a function, `fn f` for its argument. -/
inductive Frame where
  | arg (v : Val)
  | fn (f : Val)
  | letE (x : FVarId) (k : Code .pure) (σ : Env)

/-- The states of a CEK machine. -/
inductive State where
  | eval (c : Code .pure) (σ : Env) (κ : List Frame)
  | evalLet (e : LetValue .pure) (σ : Env) (κ : List Frame)
  | const (c : Name) (κ : List Frame)
  | ret (v : Val) (κ : List Frame)

inductive Step : State → State → Prop
  | letE : Step (.eval (.let d k) σ κ) (.evalLet d.value σ (.letE d.fvarId k σ :: κ))
  | zeta : Step (.ret v (.letE x k σ :: κ)) (.eval k (Env.set σ x v) κ)
  | fun : Step (.eval (.fun d k) σ κ) (.eval k (Env.set σ d.fvarId (.clo σ ⟨paramIds d.params, d.value⟩)) κ)
  | jp : Step (.eval (.jp d k) σ κ) (.eval k (Env.set σ d.fvarId (.clo σ ⟨paramIds d.params, d.value⟩)) κ)
  | jmp : σ j = some (.clo σ' f) → Env.args σ as = some vs → vs.length = f.params.length →
      Step (.eval (.jmp j as) σ κ) (.eval f.body (Env.setN σ' f.params vs) κ)
  | iota : σ c.discr = some v → selectAlt (Γ.ctors c.typeName) c.alts.toList v = some (f, vs) →
      Step (.eval (.cases c) σ κ) (.eval f.body (Env.setN σ f.params vs) κ)
  | return : σ x = some v → Step (.eval (.return x) σ κ) (.ret v κ)
  | erased : Step (.evalLet .erased σ κ) (.ret .erased κ)
  | lit : Step (.evalLet (.lit l) σ κ) (.ret (.lit l) κ)
  | proj : σ x = some v → Γ.structCtor S = some k → v.field? k i = some w →
      Step (.evalLet (.proj S i x) σ κ) (.ret w κ)
  | app : σ f = some v → Env.args σ as = some vs → Step (.evalLet (.fvar f as) σ κ) (.ret v (vs.map .arg ++ κ))
  | constApp : Env.args σ as = some vs → Step (.evalLet (.const c us as) σ κ) (.const c (vs.map .arg ++ κ))
  | delta : Γ.decls c = some (.defn f) → f.params = [] → Step (.const c κ) (.eval f.body (fun _ => none) κ)
  | lam : Γ.decls c = some (.defn f) → f.params ≠ [] → Step (.const c κ) (.ret (.clo (fun _ => none) f) κ)
  | ctorOrPrim : Γ.decls c = some d → d.mkConstApp? c [] = some v → Step (.const c κ) (.ret v κ)
  | arg : Step (.ret f (.arg v :: κ)) (.ret v (.fn f :: κ))
  | appErased : Step (.ret a (.fn .erased :: κ)) (.ret .erased κ)
  | beta : f.params = [p] → Step (.ret a (.fn (.clo σ f) :: κ)) (.eval f.body (Env.set σ p a) κ)
  | more : f.params = p :: ps → ps ≠ [] →
      Step (.ret a (.fn (.clo σ f) :: κ)) (.ret (.clo (Env.set σ p a) ⟨ps, f.body⟩) κ)
  | pap : Γ.decls c = some d → d.mkConstApp? c (as ++ [a]) = some v → Step (.ret a (.fn (.pap c as) :: κ)) (.ret v κ)

section
variable {Γ : Decls}

grind_pattern Step.letE => Step Γ, State.eval (.let d k) σ κ
grind_pattern Step.zeta => Step Γ, State.ret v (.letE x k σ :: κ)
grind_pattern Step.fun => Step Γ, State.eval (.fun d k) σ κ
grind_pattern Step.jp => Step Γ, State.eval (.jp d k) σ κ
grind_pattern Step.jmp => Step Γ, State.eval (.jmp j as) σ κ, some (Val.clo σ' f), some vs
grind_pattern Step.iota => Step Γ, State.eval (.cases c) σ κ, some v, some (f, vs)
grind_pattern Step.return => Step Γ, State.eval (.return x) σ κ, some v
grind_pattern Step.erased => Step Γ, State.evalLet .erased σ κ
grind_pattern Step.lit => Step Γ, State.evalLet (.lit l) σ κ
grind_pattern Step.proj => Step Γ, State.evalLet (.proj S i x) σ κ, some v, v.field? k i, some w
grind_pattern Step.app => Step Γ, State.evalLet (.fvar f as) σ κ, some v, some vs
grind_pattern Step.constApp => Step Γ, State.evalLet (.const c us as) σ κ, some vs
grind_pattern Step.delta => Step Γ, State.const c κ, some (Decl.defn f)
grind_pattern Step.lam => Step Γ, State.const c κ, some (Decl.defn f)
grind_pattern Step.ctorOrPrim => Step Γ, State.const c κ, some d, d.mkConstApp? c [], some v
grind_pattern Step.arg => Step Γ, State.ret f (.arg v :: κ)
grind_pattern Step.appErased => Step Γ, State.ret a (.fn .erased :: κ)
grind_pattern Step.beta => Step Γ, State.ret a (.fn (.clo σ f) :: κ), [p]
grind_pattern Step.more => Step Γ, State.ret a (.fn (.clo σ f) :: κ), p :: ps
grind_pattern Step.pap => Step Γ, State.ret a (.fn (.pap c as) :: κ), some d, d.mkConstApp? c (as ++ [a]), some v

theorem Step.not_normal (h : Step Γ s t) (h' : Normal (Step Γ) s) : False := h'.not_rel h
grind_pattern Step.not_normal => Normal (Step Γ) s, Step Γ s t

@[grind =] theorem normal_jmp : Normal (Step Γ) (.eval (.jmp j as) σ κ) ↔ ∀ σ' f vs,
    σ j = some (.clo σ' f) → Env.args σ as = some vs → vs.length ≠ f.params.length := by normal_by_cases Step
@[grind =] theorem normal_cases : Normal (Step Γ) (.eval (.cases c) σ κ) ↔
    ∀ v, σ c.discr = some v → selectAlt (Γ.ctors c.typeName) c.alts.toList v = none := by normal_by_cases Step
@[grind =] theorem normal_return : Normal (Step Γ) (.eval (.return x) σ κ) ↔ σ x = none := by normal_by_cases Step
@[grind .] theorem normal_unreach : Normal (Step Γ) (.eval (.unreach t) σ κ) := by normal_by_cases Step
@[grind =] theorem normal_proj : Normal (Step Γ) (.evalLet (.proj S i x) σ κ) ↔
    ∀ v k, σ x = some v → Γ.structCtor S = some k → v.field? k i = none := by normal_by_cases Step
@[grind =] theorem normal_app : Normal (Step Γ) (.evalLet (.fvar f as) σ κ) ↔
    ∀ v, σ f = some v → Env.args σ as = none := by normal_by_cases Step
@[grind =] theorem normal_constApp : Normal (Step Γ) (.evalLet (.const c us as) σ κ) ↔ Env.args σ as = none := by normal_by_cases Step
@[grind =] theorem normal_const : Normal (Step Γ) (.const c κ) ↔
    ∀ d, Γ.decls c = some d → (∀ f, d ≠ .defn f) ∧ d.mkConstApp? c [] = none := by normal_by_cases Step
@[grind =] theorem normal_clo : Normal (Step Γ) (.ret a (.fn (.clo σ f) :: κ)) ↔ f.params = [] := by
  rcases f with ⟨_ | ⟨p, _ | _⟩, b⟩ <;> normal_by_cases Step
@[grind =] theorem normal_pap : Normal (Step Γ) (.ret a (.fn (.pap c as) :: κ)) ↔
    ∀ d, Γ.decls c = some d → d.mkConstApp? c (as ++ [a]) = none := by normal_by_cases Step
@[grind .] theorem normal_fn_lit : Normal (Step Γ) (.ret a (.fn (.lit l) :: κ)) := by normal_by_cases Step
@[grind .] theorem normal_fn_data : Normal (Step Γ) (.ret a (.fn (.data k vs) :: κ)) := by normal_by_cases Step

theorem Step.deterministic : Deterministic (Step Γ) := by
  intro s t u h h'
  grind [cases Step]

end

@[grind] def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

theorem State.normal_of_isFinal {Γ : Decls} {s : State} (h : s.isFinal) : Normal (Step Γ) s := by
  rintro ⟨t, h'⟩
  grind [cases Step]

def State.init (c : Name) : State := .const c []

end LCNF.Pure

end OpSem
