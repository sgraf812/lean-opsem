import OpSem.CK.State
import OpSem.Contextual.Step
open Lean

namespace OpSem.CK

open Contextual (Red)

variable (Δ : Name → Option CDecl)

inductive Step : State → State → Prop
  | app : Step (.ev (.app f a) K) (.ev f (.appL a :: K))
  | letE : Step (.ev (.letE n t e b nd) K) (.ev e (.letE n t b nd :: K))
  | proj : Step (.ev (.proj S i e) K) (.ev e (.proj S i :: K))
  | mdata : Step (.ev (.mdata m e) K) (.ev e (.mdata m :: K))
  | erased : Step (.ev erased K) (.ret erased K)
  | lit : Step (.ev (.lit l) K) (.ret (.lit l) K)
  | lam : Step (.ev (.lam n t b bi) K) (.ret (.lam n t b bi) K)
  | constValue : Δ c = some d → d.valueAt 0 = true → Step (.ev (.const c us) K) (.ret (.const c us) K)
  | sort : Step (.ev (.sort u) K) (.ret (.sort u) K)
  | forallE : Step (.ev (.forallE n t b bi) K) (.ret (.forallE n t b bi) K)
  | constRed : Red Δ (.const c us) x → Step (.ev (.const c us) K) (.ev x K)
  | arg : Strict Δ f → Step (.ret f (.appL a :: K)) (.ev a (.appR f :: K))
  | lazyRed : ¬ Strict Δ f → Red Δ (.app f a) x → Step (.ret f (.appL a :: K)) (.ev x K)
  | lazyVal : ¬ Strict Δ f → Value Δ (.app f a) → Step (.ret f (.appL a :: K)) (.ret (.app f a) K)
  | red : (∀ a, F ≠ .appL a) → Red Δ (F.plug v) x → Step (.ret v (F :: K)) (.ev x K)
  | val : (∀ a, F ≠ .appL a) → Value Δ (F.plug v) → Step (.ret v (F :: K)) (.ret (F.plug v) K)

abbrev Steps := Star (Step Δ)

end OpSem.CK
