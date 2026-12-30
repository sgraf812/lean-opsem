module

public import OpSem.Expr.Step
public import OpSem.LCNF.Pure.Step
public import OpSem.Relation.Safe

open Lean Lean.Compiler.LCNF Relation

@[expose] public section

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
  Safe (Expr.Step Δ) Expr.State.isFinal (.init c) ∧ ∀ v, Steps (Expr.Step Δ) (.init c) (.ret v []) →
    ∃ w, Steps (LCNF.Pure.Step Γ) (.init c) (.ret w []) ∧ Agree v w

end ToLCNF

end OpSem
