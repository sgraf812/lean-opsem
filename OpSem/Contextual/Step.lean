import OpSem.Syntax.Ctx
import OpSem.Reduce.Delta
import OpSem.Reduce.Iota
import OpSem.Reduce.Value
import OpSem.Relation.Star
open Lean

namespace OpSem.Contextual

variable (Δ : Name → Option CDecl)

inductive EFrame : Frame → Prop
  | appL : EFrame (.appL a)
  | appR : Value Δ f → Strict Δ f → EFrame (.appR f)
  | letE : EFrame (.letE n t b nd)
  | proj : EFrame (.proj S i)
  | mdata : EFrame (.mdata m)

def ECtx (K : Ctx) : Prop := ∀ F ∈ K, EFrame Δ F

inductive Ready : CDecl → Expr → Prop
  | const : Δ c = some d → Ready d (.const c us)
  | app : Value Δ f → f.getAppFn = .const c us → Δ c = some d →
      (d.strictAt (Model.getAppArgs f).length = true → Value Δ a) → Ready d (.app f a)

inductive Red : Expr → Expr → Prop
  | constErased : Δ c = some .erased → Red (.const c us) erased
  | erasedApp : Value Δ a → Red (.app erased a) erased
  | mdata : Value Δ v → Red (.mdata m v) v
  | beta : Value Δ a → Red (.app (.lam n t b bi) a) (Model.instantiate1 b a)
  | zeta : Value Δ v → Red (.letE n t v b nd) (Model.instantiate1 b v)
  | projErased : Red (.proj S i erased) erased
  | proj : Value Δ v → v.getAppFn = .const k us → Δ k = some (.ctor np nf) →
      (Model.getAppArgs v).length = np + nf → (Model.getAppArgs v)[np + i]? = some w → Red (.proj S i v) w
  | delta : Ready Δ d e → Delta d e x → Red e x
  | iota : Ready Δ d e → Iota d e x → Red e x

inductive Step : Expr → Expr → Prop
  | ctx : ECtx Δ K → Red Δ r c → Step (Ctx.plug K r) (Ctx.plug K c)

abbrev Steps := Star (Step Δ)

variable {Δ}

theorem ECtx.nil : ECtx Δ [] := fun _ h => nomatch h

theorem ECtx.tail (h : ECtx Δ (F :: K)) : ECtx Δ K := fun F' hF' => h F' (List.mem_cons_of_mem _ hF')

theorem ECtx.cons (hF : EFrame Δ F) (h : ECtx Δ K) : ECtx Δ (F :: K) := by
  intro F' hF'
  rcases List.mem_cons.mp hF' with rfl | hF'
  · exact hF
  · exact h F' hF'

theorem ECtx.append (h : ECtx Δ K) (hF : EFrame Δ F) : ECtx Δ (K ++ [F]) := by
  intro F' hF'
  rcases List.mem_append.mp hF' with hF' | hF'
  · exact h F' hF'
  · rw [List.mem_singleton.mp hF']; exact hF

end OpSem.Contextual
