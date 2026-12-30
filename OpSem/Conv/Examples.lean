import OpSem.Conv.Chain
import OpSem.Conv.Scoped
import OpSem.Conv.Prims
import OpSem.Examples.Programs
open Lean Relation OpSem.Contextual OpSem.Examples

namespace OpSem.Conv.Examples

variable {Δ Δ' : Name → Option CDecl} {R : Expr → Prop}

def P (a b : Expr) : Expr := .app (.app (.const `P []) a) b

theorem P_fst (hp : Δ `P = some (.ctor 0 2)) : TransGen (Sub Δ) a (P a b) :=
  .tail (.single (.argStrict (.constValue hp rfl) rfl hp rfl)) .fn

theorem substs_P : substs σs (P a b) = P (substs σs a) (substs σs b) := by
  induction σs generalizing a b with
  | nil => rfl
  | cons σ σs ih => simpa [substs, P, Model.instantiateAt] using ih

-- `(s, s)` and `let y := s; (y, y)`, where `s` can have free variables.
theorem share_pair (hp : Δ `P = some (.ctor 0 2)) (hs : Conv Δ Δ' R s s') :
    Conv Δ Δ' R (P s s) (.letE `y ◾ s' (P (.bvar 0) (.bvar 0)) false) := by
  have e : Model.instantiateAt [s] 0 (P (.bvar 0) (.bvar 0)) = P s s := by
    simp [P, Model.instantiateAt, Model.liftLooseBVars_zero]
  have := Conv.share (Δ := Δ) (Δ' := Δ') (R := R) (n := `y) (t := ◾) (nd := false) (s := s)
    (b := P (.bvar 0) (.bvar 0)) nofun ?_ (.refl _) hs
  · rwa [e] at this
  · intro σs v _ _ _
    rw [e, substs_P]
    exact P_fst hp

-- `(s, fun z => s)` and `let y := s; (y, fun z => y)`.
theorem share_under_lam (hp : Δ `P = some (.ctor 0 2)) (hs : Closed 0 s) (hss : Conv Δ Δ' R s s') :
    Conv Δ Δ' R (P s (.lam `z ◾ s .default))
      (.letE `y ◾ s' (P (.bvar 0) (.lam `z ◾ (.bvar 1) .default)) false) := by
  have e : Model.instantiateAt [s] 0 (P (.bvar 0) (.lam `z ◾ (.bvar 1) .default)) =
      P s (.lam `z ◾ s .default) := by
    simp [P, Model.instantiateAt, hs.lift (Nat.zero_le _), show Model.instantiateAt [s] 0 ◾ = ◾ from rfl]
  have h := Conv.share (Δ := Δ) (Δ' := Δ') (R := R) (n := `y) (t := ◾) (nd := false) (s := s)
    (b := P (.bvar 0) (.lam `z ◾ (.bvar 1) .default)) nofun ?_ (.refl _) hss
  · rwa [e] at h
  · intro σs v _ _ _
    rw [e, substs_P]
    exact P_fst hp

-- A projection function that is unfolded at `np + 1` arguments.
theorem unfold_proj (ha : Δ `add = some (.defn [] 2 (lam (lam (.proj `Add 0 (.bvar 0)))))) :
    Conv Δ Δ' R (.app (.app (.const `add []) ◾) (.bvar 0)) (.proj `Add 0 (.bvar 0)) := by
  refine .delta (as := [◾, .bvar 0]) (as' := [◾, .bvar 0]) (xs := [(`x, .sort 0, .default), (`x, .sort 0, .default)])
    (b := .proj `Add 0 (.bvar 0)) (b' := .proj `Add 0 (.bvar 0)) (c := `add) (us := [])
    ha rfl rfl rfl (by simp [Closed]) (.refl _) ?_ ?_
  · intro i a a' h h'; rw [h] at h'; cases h'; exact .refl _
  · exact fun a h => .arg h

/-! ### Sharing an argument of a function parameter

With `s = mdata 1`, the programs `(fun f => f s s) P` and `(fun f => let y := s; f y y) P`. In the run
of the first program, the parameter `f` stands for the constructor `P`, whose fields are strict. -/

def pairs : Name → Option CDecl
  | `P => some (.ctor 0 2)
  | _ => none

def s : Expr := .mdata {} (nat 1)
def dup (f : Expr) : Expr := .app (.app f s) s
def dupProg : Expr := .app (lam (dup (.bvar 0))) (.const `P [])
def dupShared : Expr :=
  .app (lam (.letE `y ◾ s (.app (.app (.bvar 1) (.bvar 0)) (.bvar 0)) false)) (.const `P [])

inductive DupRun : Expr → Prop
  | prog : DupRun dupProg
  | fn : DupRun (lam (dup (.bvar 0)))
  | ctor : DupRun (.const `P [])
  | body : DupRun (dup (.const `P []))
  | one : DupRun (.app (.const `P []) s)
  | arg : DupRun s
  | lit : DupRun (nat 1)
  | oneV : DupRun (.app (.const `P []) (nat 1))
  | bodyV : DupRun (P (nat 1) (nat 1))

theorem pairs_closed : DClosed pairs where
  defn h := by unfold pairs at h; split at h <;> cases h
  prim h := by unfold pairs at h; split at h <;> cases h

theorem pairs_conv : DConv pairs pairs R := fun c d h => ⟨d, h, by
  unfold pairs at h; split at h <;> cases h; exact .ctor⟩

theorem no_red (h : Delta (.ctor 0 2) e x ∨ Iota (.ctor 0 2) e x) : False := by
  rcases h with h | h <;> cases h

theorem eval_s : Eval pairs s (nat 1) := .mdata .lit
theorem eval_ctor (hp : Δ `P = some (.ctor 0 2)) : Eval Δ (.const `P []) (.const `P []) :=
  .constValue hp rfl
theorem eval_one (hp : Δ `P = some (.ctor 0 2)) (h : Eval Δ a v) :
    Eval Δ (.app (.const `P []) a) (.app (.const `P []) v) :=
  .app (eval_ctor hp) (.value rfl hp (.strict h) rfl)
theorem eval_P (hp : Δ `P = some (.ctor 0 2)) (h : Eval Δ a v) (h' : Eval Δ b w) :
    Eval Δ (P a b) (P v w) :=
  .app (eval_one hp h) (.value (d := .ctor 0 2) rfl hp (.strict h') rfl)

theorem eval_prog : Eval pairs dupProg (P (nat 1) (nat 1)) :=
  .app .lam (.beta (eval_ctor rfl) (eval_P rfl eval_s eval_s))

theorem sub_ctor_app (hp : Δ `P = some (.ctor 0 2)) (hf : Eval Δ f vf) (hfn : vf.getAppFn = .const `P [])
    (h : Sub Δ y (.app f a)) : y = f ∨ y = a := by
  cases h with
  | fn => exact .inl rfl
  | argLam | argErased | argStrict => exact .inr rfl
  | beta h => cases Eval.det hf h; simp [Expr.getAppFn] at hfn
  | red h hfn' hd _ hr =>
    cases Eval.det hf h; rw [hfn] at hfn'; cases hfn'; rw [hp] at hd; cases hd; exact (no_red hr).elim

theorem dup_run : Run pairs DupRun where
  sub h hs := by
    cases h with
    | prog =>
      cases hs with
      | fn => exact .fn
      | argLam | argErased | argStrict => exact .ctor
      | beta h h' => cases h; cases Eval.det (eval_ctor rfl) h'; exact .body
      | red h hfn => cases h; simp [Expr.getAppFn] at hfn
    | fn | lit => cases hs
    | ctor => cases hs with | const hd hr => cases hd; exact (no_red hr).elim
    | body => rcases sub_ctor_app rfl (eval_one rfl eval_s) rfl hs with rfl | rfl <;> constructor
    | one | oneV => rcases sub_ctor_app rfl (eval_ctor rfl) rfl hs with rfl | rfl <;> constructor
    | arg => cases hs; exact .lit
    | bodyV => rcases sub_ctor_app rfl (eval_one rfl .lit) rfl hs with rfl | rfl <;> constructor
  value h hv := by
    cases h with
    | prog => cases Eval.det eval_prog hv; exact .bodyV
    | fn => cases hv; exact .fn
    | ctor => cases Eval.det (eval_ctor rfl) hv; exact .ctor
    | body => cases Eval.det (eval_P rfl eval_s eval_s) hv; exact .bodyV
    | one => cases Eval.det (eval_one rfl eval_s) hv; exact .oneV
    | arg => cases Eval.det eval_s hv; exact .lit
    | lit => cases hv; exact .lit
    | oneV => cases Eval.det (eval_one rfl .lit) hv; exact .oneV
    | bodyV => cases Eval.det (eval_P rfl .lit .lit) hv; exact .bodyV

theorem s_closed : Closed 0 s := trivial

theorem substs_dup : substs σs (dup f) = dup (substs σs f) := by
  induction σs generalizing f with
  | nil => rfl
  | cons σ σs ih => exact ih (f := Model.instantiateAt σ.1 σ.2 f)

theorem dup_needs : Needs pairs DupRun s (dup (.bvar 0)) := by
  intro σs v hR _ _
  rw [substs_dup] at hR ⊢
  rw [substs_closed s_closed]
  generalize substs σs (.bvar 0) = f at hR
  generalize h : dup f = e at hR
  cases hR <;> cases h
  exact P_fst rfl

theorem dup_link : Link (pairs, dupProg) (pairs, dupShared) where
  source := ⟨pairs_closed, by simp [dupProg, dup, s, lam, nat, Closed]⟩
  target := ⟨pairs_closed, by simp [dupShared, s, lam, nat, Closed]⟩
  conv := ⟨DupRun, dup_run, .prog, pairs_conv, .app (.lam (.share (s := s)
    (b := .app (.app (.bvar 1) (.bvar 0)) (.bvar 0)) nofun dup_needs (.refl _) (.refl _))) .const⟩

example : ∃ v, Eval pairs dupShared v ∧ Link (pairs, P (nat 1) (nat 1)) (pairs, v) :=
  dup_link.eval eval_prog

end OpSem.Conv.Examples
