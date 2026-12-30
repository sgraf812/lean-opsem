module

public import OpSem.LCNF.Pure.Val

open Lean Lean.Compiler.LCNF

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
  | delta : Γ.decl c = some (.defn ([], b)) → Step (.const c κ) (.eval b (fun _ => none) κ)
  | lam : Γ.decl c = some (.defn (ps, b)) → ps ≠ [] → Step (.const c κ) (.ret (.clo (fun _ => none) (ps, b)) κ)
  | const : Γ.decl c = some d → construct d c [] = some v → Step (.const c κ) (.ret v κ)
  | arg : Step (.ret f (.arg v :: κ)) (.ret v (.fn f :: κ))
  | appErased : Step (.ret a (.fn .erased :: κ)) (.ret .erased κ)
  | beta : Step (.ret a (.fn (.clo σ ([p], b)) :: κ)) (.eval b (Env.set σ p a) κ)
  | more : ps ≠ [] → Step (.ret a (.fn (.clo σ (p :: ps, b)) :: κ)) (.ret (.clo (Env.set σ p a) (ps, b)) κ)
  | pap : Γ.decl c = some d → construct d c (as ++ [a]) = some v → Step (.ret a (.fn (.pap c as) :: κ)) (.ret v κ)

def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

@[grind =] theorem State.isFinal_eval : (State.eval c σ κ).isFinal = false := rfl
@[grind =] theorem State.isFinal_evalLet : (State.evalLet e σ κ).isFinal = false := rfl
@[grind =] theorem State.isFinal_const : (State.const c κ).isFinal = false := rfl
@[grind =] theorem State.isFinal_nil : (State.ret v []).isFinal = true := rfl
@[grind =] theorem State.isFinal_cons : (State.ret v (F :: κ)).isFinal = false := rfl

def State.init (c : Name) : State := .const c []

end LCNF.Pure

end OpSem
