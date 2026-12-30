import OpSem.Syntax.CDecl
import OpSem.Syntax.Model
open Lean

namespace OpSem

variable (Δ : Name → Option CDecl)

inductive Value : Expr → Prop
  | erased : Value erased
  | lit : Value (.lit l)
  | lam : Value (.lam n t b bi)
  | sort : Value (.sort u)
  | forallE : Value (.forallE n t b bi)
  | const : Δ c = some d → d.valueAt 0 = true → Value (.const c us)
  | app : Value f → f.getAppFn = .const c us → Δ c = some d →
      d.valueAt ((Model.getAppArgs f).length + 1) = true →
      (d.strictAt (Model.getAppArgs f).length = true → Value a) → Value (.app f a)

inductive Strict : Expr → Prop
  | lam : Strict (.lam n t b bi)
  | erased : Strict erased
  | const : f.getAppFn = .const c us → Δ c = some d →
      d.strictAt (Model.getAppArgs f).length = true → Strict f

variable {Δ}

theorem Strict.strictAt (h : Strict Δ f) (hfn : f.getAppFn = .const c us) (hd : Δ c = some d) :
    d.strictAt (Model.getAppArgs f).length = true := by
  cases h with
  | lam => simp [Expr.getAppFn] at hfn
  | erased => simp at hfn
  | const hfn' hd' hs =>
    rw [hfn] at hfn'; cases hfn'
    rw [hd] at hd'; cases hd'
    exact hs

theorem Value.arg (h : Value Δ v) (hc : v.getAppFn = .const c us) (hd : Δ c = some d)
    (hw : (Model.getAppArgs v)[j]? = some w) (hs : d.strictAt j = true) : Value Δ w := by
  induction h generalizing j with
  | @app f c' us' d' a _ hf hd' _ ha ih =>
    simp only [Expr.getAppFn] at hc
    rw [hc] at hf; cases hf
    rw [hd] at hd'; cases hd'
    simp only [Model.getAppArgs] at hw
    rcases Nat.lt_or_ge j (Model.getAppArgs f).length with hj | hj
    · rw [List.getElem?_append_left hj] at hw
      exact ih hc hw hs
    · rw [List.getElem?_append_right hj] at hw
      cases hk : j - (Model.getAppArgs f).length with
      | zero =>
        rw [hk] at hw
        cases hw
        have : j = (Model.getAppArgs f).length := by omega
        subst this
        exact ha hs
      | succ k => rw [hk] at hw; simp at hw
  | _ => simp_all [Model.getAppArgs, Expr.getAppFn]

theorem Value.valueAt {ls : List Level} (h : Value Δ v) (hfn : v.getAppFn = .const k ls) :
    ∃ d, Δ k = some d ∧ d.valueAt (Model.getAppArgs v).length = true := by
  cases h with
  | const hd hv => cases hfn; exact ⟨_, hd, hv⟩
  | app _ hfn' hd hv =>
    simp only [Expr.getAppFn] at hfn
    rw [hfn'] at hfn; cases hfn
    exact ⟨_, hd, by simpa [Model.getAppArgs] using hv⟩
  | erased => simp at hfn
  | lit | lam | sort | forallE => simp [Expr.getAppFn] at hfn

end OpSem
