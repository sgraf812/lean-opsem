import OpSem.Expr.Eval
open Lean

namespace OpSem

namespace Examples

/-- `f x`, the body of the function `f := fun x => f x`. -/
def fx : Expr := .app (.const `f []) (.bvar 0)

def Δf : Expr.Decls where
  decl c := if c = `f then some (.defn (.lam `x (.sort 0) fx .default)) else none
  elim _ := none

theorem fx_timeout : ∀ n (ρ : Expr.Env Expr.Val), Expr.eval Δf n fx (ρ.push v) = .timeout
  | 0, _ | 1, _ | 2, _ => rfl
  | n + 3, _ => fx_timeout (n + 1) {}

end Examples

end OpSem
