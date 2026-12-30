import OpSem.LCNF.Pure.Val
open Lean Lean.Compiler.LCNF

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
  | eval (c : Code .pure) (σ : Env) (K : List Frame)
  | evalLet (e : LetValue .pure) (σ : Env) (K : List Frame)
  | const (c : Name) (K : List Frame)
  | ret (v : Val) (K : List Frame)

inductive Step : State → State → Prop
  | letE : Step (.eval (.let d k) σ K) (.evalLet d.value σ (.letE d.fvarId k σ :: K))
  | zeta : Step (.ret v (.letE x k σ :: K)) (.eval k (Env.set σ x v) K)
  | fun : Step (.eval (.fun (.mk f n ps t b) k) σ K) (.eval k (Env.set σ f (.clo σ (paramIds ps, b))) K)
  | jp : Step (.eval (.jp (.mk f n ps t b) k) σ K) (.eval k (Env.set σ f (.clo σ (paramIds ps, b))) K)
  | jmp : σ j = some (.clo σ' (ps, b)) → Env.args σ as = some vs → vs.length = ps.length →
      Step (.eval (.jmp j as) σ K) (.eval b (Env.bind σ' ps vs) K)
  | iota : σ x = some v → view (Γ.ctors T) v = some (k, vs) → altFor k alts.toList = some (ps, b) →
      Step (.eval (.cases (.mk T t x alts)) σ K) (.eval b (Env.bind σ ps vs) K)
  | return : σ x = some v → Step (.eval (.return x) σ K) (.ret v K)
  | erased : Step (.evalLet .erased σ K) (.ret .erased K)
  | lit : Step (.evalLet (.lit l) σ K) (.ret (.lit l) K)
  | proj : σ x = some v → field i v = some w → Step (.evalLet (.proj S i x) σ K) (.ret w K)
  | app : σ f = some v → Env.args σ as = some vs → Step (.evalLet (.fvar f as) σ K) (.ret v (vs.map .arg ++ K))
  | constApp : Env.args σ as = some vs → Step (.evalLet (.const c us as) σ K) (.const c (vs.map .arg ++ K))
  | delta : Γ.decl c = some (.defn ([], b)) → Step (.const c K) (.eval b (fun _ => none) K)
  | lam : Γ.decl c = some (.defn (p :: ps, b)) → Step (.const c K) (.ret (.clo (fun _ => none) (p :: ps, b)) K)
  | const : Γ.decl c = some d → construct d c [] = some v → Step (.const c K) (.ret v K)
  | arg : Step (.ret f (.arg v :: K)) (.ret v (.fn f :: K))
  | appErased : Step (.ret a (.fn .erased :: K)) (.ret .erased K)
  | beta : Step (.ret a (.fn (.clo σ ([p], b)) :: K)) (.eval b (Env.set σ p a) K)
  | more : Step (.ret a (.fn (.clo σ (p :: q :: ps, b)) :: K)) (.ret (.clo (Env.set σ p a) (q :: ps, b)) K)
  | pap : Γ.decl c = some d → construct d c (as ++ [a]) = some v → Step (.ret a (.fn (.pap c as) :: K)) (.ret v K)

def State.Final (s : State) : Prop := ∃ v, s = .ret v []

def State.init (c : Name) : State := .const c []

end LCNF.Pure

end OpSem
