import OpSem.Expr.Step
import OpSem.LCNF.Pure.Step
import OpSem.Machine.Steps
open Lean Lean.Compiler.LCNF

namespace OpSem

namespace ToLCNF

def litValue : Literal → LitValue
  | .natVal n => .nat n
  | .strVal s => .str s
  | .byteArrayVal b => .byteArray b

/-- `Agree v w`: `v` and `w` are the same data. Functions agree with all functions. -/
inductive Agree : Expr.Val → LCNF.Pure.Val → Prop where
  | erased : Agree .erased .erased
  | lit : Agree (.lit l) (.lit (litValue l))
  | data : (h : vs.length = ws.length) → (∀ (i : Nat) (_ : i < vs.length), Agree vs[i] ws[i]) →
      Agree (.data k vs) (.data k ws)
  | fn : v matches .clo .. | .pap .. → w matches .clo .. | .pap .. → Agree v w

/-- The LCNF program `c` in `Γ` refines the program `c` in `Δ`. -/
def Refines (Δ : Expr.Decls) (Γ : LCNF.Pure.Decls) (c : Name) : Prop :=
  Safe (Expr.Step Δ) Expr.State.Final (.init c) ∧ ∀ v, Steps (Expr.Step Δ) (.init c) (.ret v []) →
    ∃ w, Steps (LCNF.Pure.Step Γ) (.init c) (.ret w []) ∧ Agree v w

end ToLCNF

end OpSem
