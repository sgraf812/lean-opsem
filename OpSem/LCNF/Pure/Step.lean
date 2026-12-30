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

@[grind cases] inductive Step : State → State → Prop
  | letE : Step (.eval (.let d k) σ κ) (.evalLet d.value σ (.letE d.fvarId k σ :: κ))
  | zeta : Step (.ret v (.letE x k σ :: κ)) (.eval k (Env.set σ x v) κ)
  | fun : Step (.eval (.fun (.mk f n ps t b) k) σ κ) (.eval k (Env.set σ f (.clo σ (paramIds ps, b))) κ)
  | jp : Step (.eval (.jp (.mk f n ps t b) k) σ κ) (.eval k (Env.set σ f (.clo σ (paramIds ps, b))) κ)
  | jmp : σ j = some (.clo σ' (ps, b)) → Env.args σ as = some vs → vs.length = ps.length →
      Step (.eval (.jmp j as) σ κ) (.eval b (Env.setN σ' ps vs) κ)
  | iota : σ x = some v → selectAlt (Γ.ctors T) alts.toList v = some ((ps, b), vs) →
      Step (.eval (.cases (.mk T t x alts)) σ κ) (.eval b (Env.setN σ ps vs) κ)
  | return : σ x = some v → Step (.eval (.return x) σ κ) (.ret v κ)
  | erased : Step (.evalLet .erased σ κ) (.ret .erased κ)
  | lit : Step (.evalLet (.lit l) σ κ) (.ret (.lit l) κ)
  | proj : σ x = some v → v.field? S i = some w → Step (.evalLet (.proj S i x) σ κ) (.ret w κ)
  | app : σ f = some v → Env.args σ as = some vs → Step (.evalLet (.fvar f as) σ κ) (.ret v (vs.map .arg ++ κ))
  | constApp : Env.args σ as = some vs → Step (.evalLet (.const c us as) σ κ) (.const c (vs.map .arg ++ κ))
  | delta : Γ.decls c = some (.defn ([], b)) → Step (.const c κ) (.eval b (fun _ => none) κ)
  | lam : Γ.decls c = some (.defn (ps, b)) → ps ≠ [] → Step (.const c κ) (.ret (.clo (fun _ => none) (ps, b)) κ)
  | ctorOrPrim : Γ.decls c = some d → d.apply? c [] = some v → Step (.const c κ) (.ret v κ)
  | arg : Step (.ret f (.arg v :: κ)) (.ret v (.fn f :: κ))
  | appErased : Step (.ret a (.fn .erased :: κ)) (.ret .erased κ)
  | beta : Step (.ret a (.fn (.clo σ ([p], b)) :: κ)) (.eval b (Env.set σ p a) κ)
  | more : ps ≠ [] → Step (.ret a (.fn (.clo σ (p :: ps, b)) :: κ)) (.ret (.clo (Env.set σ p a) (ps, b)) κ)
  | pap : Γ.decls c = some d → d.apply? c (as ++ [a]) = some v → Step (.ret a (.fn (.pap c as) :: κ)) (.ret v κ)

section
variable {Γ : Decls}

grind_pattern Step.letE => Normal (Step Γ) (State.eval (.let d k) σ κ)
grind_pattern Step.zeta => Normal (Step Γ) (State.ret v (.letE x k σ :: κ))
grind_pattern Step.fun => Normal (Step Γ) (State.eval (.fun (.mk f n ps t b) k) σ κ)
grind_pattern Step.jp => Normal (Step Γ) (State.eval (.jp (.mk f n ps t b) k) σ κ)
grind_pattern Step.jmp => Normal (Step Γ) (State.eval (.jmp j as) σ κ), some (Val.clo σ' (ps, b)), some vs
grind_pattern Step.iota => Normal (Step Γ) (State.eval (.cases (.mk T t x alts)) σ κ), some v, some ((ps, b), vs)
grind_pattern Step.return => Normal (Step Γ) (State.eval (.return x) σ κ), some v
grind_pattern Step.erased => Normal (Step Γ) (State.evalLet .erased σ κ)
grind_pattern Step.lit => Normal (Step Γ) (State.evalLet (.lit l) σ κ)
grind_pattern Step.proj => Normal (Step Γ) (State.evalLet (.proj S i x) σ κ), some v, some w
grind_pattern Step.app => Normal (Step Γ) (State.evalLet (.fvar f as) σ κ), some v, some vs
grind_pattern Step.constApp => Normal (Step Γ) (State.evalLet (.const c us as) σ κ), some vs
grind_pattern Step.delta => Normal (Step Γ) (State.const c κ), some (Decl.defn ([], b))
grind_pattern Step.lam => Normal (Step Γ) (State.const c κ), some (Decl.defn (ps, b))
grind_pattern Step.ctorOrPrim => Normal (Step Γ) (State.const c κ), some d, some v
grind_pattern Step.arg => Normal (Step Γ) (State.ret f (.arg v :: κ))
grind_pattern Step.appErased => Normal (Step Γ) (State.ret a (.fn .erased :: κ))
grind_pattern Step.beta => Normal (Step Γ) (State.ret a (.fn (.clo σ ([p], b)) :: κ))
grind_pattern Step.more => Normal (Step Γ) (State.ret a (.fn (.clo σ (p :: ps, b)) :: κ))
grind_pattern Step.pap => Normal (Step Γ) (State.ret a (.fn (.pap c as) :: κ)), some d, some v

theorem Step.not_normal (h : Step Γ s t) (h' : Normal (Step Γ) s) : False := h'.not_rel h
grind_pattern Step.not_normal => Normal (Step Γ) s, Step Γ s t

theorem Step.deterministic : Deterministic (Step Γ) := by
  intro s t u h h'
  grind

end

@[grind] def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

theorem State.normal_of_isFinal {Γ : Decls} {s : State} (h : s.isFinal) : Normal (Step Γ) s := by
  rintro ⟨t, h'⟩
  grind

def State.init (c : Name) : State := .const c []

end LCNF.Pure

end OpSem
