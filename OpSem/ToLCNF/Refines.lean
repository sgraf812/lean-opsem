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

/-- `Same R v w`: `v` and `w` are the same data, where `R` relates the functions in `v` and `w`. The
value `◾` counts as a function, because `◾` applied to an argument is `◾`. -/
inductive Same (R : Expr.Val → LCNF.Pure.Val → Prop) : Expr.Val → LCNF.Pure.Val → Prop where
  | lit : Same R (.lit l) (.lit (litValue l))
  | data : (h : vs.length = ws.length) → (∀ (i : Nat) (_ : i < vs.length), Same R vs[i] ws[i]) →
      Same R (.data k vs) (.data k ws)
  | fn : f matches .erased | .clo .. | .pap .. → g matches .erased | .clo .. | .pap .. → R f g → Same R f g

theorem Same.mono (h : Same R v w) (h' : ∀ f g, R f g → R' f g) : Same R' v w := by
  induction h with
  | lit => exact .lit
  | data h _ ih => exact .data h ih
  | fn hf hg h => exact .fn hf hg (h' _ _ h)

/-- `Agree Δ Γ n v w`: `v` and `w` are the same data, as far as `n` steps of the source machine can
observe. Two functions agree if they return values that agree for arguments that agree. If the
source function gets stuck or diverges for an argument, the other function can do anything. -/
def Agree (Δ : Expr.Decls) (Γ : LCNF.Pure.Decls) (n : Nat) : Expr.Val → LCNF.Pure.Val → Prop :=
  Same fun f g => ∀ m < n, ∀ a b, Agree Δ Γ m a b → ∀ k ≤ m, ∀ v,
    RelatesInSteps (Expr.Step Δ) (.ret a [.fn f]) (.ret v []) k →
    ∃ w, Steps (LCNF.Pure.Step Γ) (.ret b [.fn g]) (.ret w []) ∧ Agree Δ Γ (m - k) v w
termination_by n

theorem Agree.mono (h : Agree Δ Γ n v w) (hm : m ≤ n) : Agree Δ Γ m v w := by
  rw [Agree] at h ⊢
  exact h.mono fun f g h m' hm' => h m' (Nat.lt_of_lt_of_le hm' hm)

/-- The LCNF program `c` in `Γ` refines the program `c` in `Δ`. -/
def Refines (Δ : Expr.Decls) (Γ : LCNF.Pure.Decls) (c : Name) : Prop :=
  Safe (Expr.Step Δ) Expr.State.isFinal (.init c) ∧ ∀ v, Steps (Expr.Step Δ) (.init c) (.ret v []) →
    ∃ w, Steps (LCNF.Pure.Step Γ) (.init c) (.ret w []) ∧ ∀ n, Agree Δ Γ n v w

end ToLCNF

end OpSem
