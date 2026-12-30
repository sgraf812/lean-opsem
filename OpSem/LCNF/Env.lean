import OpSem.LCNF.Value
import OpSem.LCNF.Subst
open Lean Lean.Compiler.LCNF

namespace OpSem.LCNF

variable {Δ : Name → Option CDecl} {R : Expr → Prop}
  {Γ : Name → Option LDecl} {σ σ' : Env}
  {ps ys : List FVarId} {ws acc : List LVal} {x : LArg} {as xs : List LArg} {us vs : List Expr}

theorem Env.bind_nil : Env.bind σ ps [] = σ := by cases ps <;> rfl

theorem Env.bind_notMem (h : y ∉ ps) : Env.bind σ ps ws y = σ y := by
  induction ps generalizing σ ws with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at h
    cases ws with
    | nil => rfl
    | cons w ws => rw [Env.bind, ih h.2]; simp [Env.set, h.1]

theorem Env.bind_snoc (h : ps.drop acc.length = p :: ps') :
    Env.bind σ ps (acc ++ [w]) = Env.set (Env.bind σ ps acc) p w := by
  induction acc generalizing ps σ with
  | nil => cases h; simp [Env.bind, Env.bind_nil]
  | cons a acc ih =>
    cases ps with
    | nil => simp at h
    | cons q ps => exact ih (by simpa using h)

theorem Env.map_bind (hn : ps.Nodup) (hl : ps.length = ws.length) :
    ps.map (Env.bind σ ps ws) = ws.map some := by
  induction ps generalizing σ ws with
  | nil => cases ws <;> simp_all
  | cons p ps ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      rw [List.nodup_cons] at hn
      simp only [List.map_cons, Env.bind, ih hn.2 (by simpa using hl)]
      rw [Env.bind_notMem hn.1]; simp [Env.set]

theorem Env.arg_agree (h : ∀ y ∈ LArg.vars x, σ' y = σ y) : Env.arg σ' x = Env.arg σ x := by
  cases x with
  | fvar x => exact h x (by simp [LArg.vars])
  | _ => rfl

theorem Env.mapM_agree (h : ∀ x ∈ as, ∀ y ∈ LArg.vars x, σ' y = σ y) :
    as.mapM (Env.arg σ') = as.mapM (Env.arg σ) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, Env.arg_agree (h a (by simp)),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem Env.mapM_snoc (h : as.mapM (Env.arg σ) = some ws) (hx : Env.arg σ x = some w) :
    (as ++ [x]).mapM (Env.arg σ) = some (ws ++ [w]) := by
  simp [List.mapM_append, h, hx]

theorem Env.mapM_fvars (h : ys.map σ = ws.map some) :
    (ys.map (Arg.fvar : FVarId → LArg)).mapM (Env.arg σ) = some ws := by
  induction ys generalizing ws with
  | nil => cases ws <;> simp_all
  | cons y ys ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.mapM_cons, ih h.2, Env.arg, h.1]
      rfl

theorem VRel.value (h : VRel Δ R Γ v w) : Value Δ v := by
  cases h with
  | erased => exact .erased
  | nat | str => exact .lit
  | const hv | delay hv => exact hv
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => exact .lam

theorem VRels.length (h : VRels Δ R Γ vs ws) : vs.length = ws.length := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons v vs ih => cases h with | cons _ h => simp [ih h]

theorem VRels.append (h : VRels Δ R Γ vs ws) (h' : VRels Δ R Γ vs' ws') :
    VRels Δ R Γ (vs ++ vs') (ws ++ ws') := by
  induction vs generalizing ws with
  | nil => cases h; exact h'
  | cons v vs ih => cases h with | cons hv h => exact .cons hv (ih h)

theorem VRels.drop (h : VRels Δ R Γ vs ws) : VRels Δ R Γ (vs.drop n) (ws.drop n) := by
  induction n generalizing vs ws with
  | zero => simpa
  | succ n ih => cases h with
    | nil => simpa using .nil
    | cons _ h => simpa using ih h

theorem VRels.replicate : VRels Δ R Γ (List.replicate n ◾) (List.replicate n .erased) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .erased ih

theorem VRels.get {i : Nat} (h : VRels Δ R Γ vs ws) (hi : vs[i]? = some v) :
    ∃ w, ws[i]? = some w ∧ VRel Δ R Γ v w := by
  induction vs generalizing ws i with
  | nil => simp at hi
  | cons u vs ih =>
    cases h with
    | cons hv h =>
      cases i with
      | zero => cases hi; exact ⟨_, rfl, hv⟩
      | succ i => have := ih h hi; simpa using this

theorem VRels.value (h : VRels Δ R Γ vs ws) : ∀ v ∈ vs, Value Δ v := by
  intro v hv
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
  obtain ⟨_, _, h⟩ := h.get hi
  exact h.value

theorem VEnv.lookup {i : Nat} (h : VEnv Δ R Γ σ xs vs) (hi : xs[i]? = some x) :
    ∃ v w, vs[i]? = some v ∧ Env.arg σ x = some w ∧ VRel Δ R Γ v w := by
  induction xs generalizing vs i with
  | nil => simp at hi
  | cons y xs ih =>
    cases h with
    | cons hy hv h =>
      cases i with
      | zero => cases hi; exact ⟨_, _, rfl, hy, hv⟩
      | succ i => have := ih h hi; simpa using this

theorem VEnv.agree (h : VEnv Δ R Γ σ xs vs) (ha : ∀ x ∈ xs, ∀ y ∈ LArg.vars x, σ' y = σ y) :
    VEnv Δ R Γ σ' xs vs := by
  induction xs generalizing vs with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons hx hv h =>
      exact .cons ((Env.arg_agree (ha x (by simp))).trans hx) hv
        (ih h fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem VEnv.append (h : VEnv Δ R Γ σ xs vs) (h' : VEnv Δ R Γ σ xs' vs') :
    VEnv Δ R Γ σ (xs ++ xs') (vs ++ vs') := by
  induction xs generalizing vs with
  | nil => cases h; exact h'
  | cons x xs ih => cases h with | cons hx hv h => exact .cons hx hv (ih h)

theorem VEnv.length (h : VEnv Δ R Γ σ xs vs) : xs.length = vs.length := by
  induction xs generalizing vs with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | cons _ _ h => simp [ih h]

theorem VEnv.reverse (h : VEnv Δ R Γ σ xs vs) : VEnv Δ R Γ σ xs.reverse vs.reverse := by
  induction xs generalizing vs with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons hx hv h => simpa using (ih h).append (.cons hx hv .nil)

theorem VEnv.ofBind (hn : ps.Nodup) (hl : ps.length = us.length) (h : VRels Δ R Γ us ws) :
    VEnv Δ R Γ (Env.bind σ ps ws) (ps.map .fvar) us := by
  induction ps generalizing σ us ws with
  | nil => cases us <;> simp_all; exact .nil
  | cons p ps ih =>
    cases h with
    | nil => simp at hl
    | cons hv h =>
      rw [List.nodup_cons] at hn
      refine .cons ?_ hv (ih hn.2 (by simpa using hl) h)
      show Env.bind _ ps _ p = _
      rw [Env.bind_notMem hn.1]; simp [Env.set]

theorem VEnv.erased : VEnv Δ R Γ σ (List.replicate n .erased) (List.replicate n ◾) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons rfl .erased ih

theorem ApplyL.snoc (h : ApplyL Γ w ws w₁) (h' : Apply1 Γ w₁ a r) : ApplyL Γ w (ws ++ [a]) r := by
  induction ws generalizing w with
  | nil => cases h; exact .cons h' .nil
  | cons b ws ih => cases h with | cons h₁ h => exact .cons h₁ (ih h)

theorem Resume.agree (h : Resume Γ σ J w r) (ha : ∀ y ∈ J.vars, σ' y = σ y) :
    Resume Γ σ' J w r := by
  cases h with
  | ret => exact .ret
  | jmp hj h => exact .jmp ((ha _ (by simp [Cont.vars])).trans hj) h
  | app hy h => exact .app ((List.map_congr_left ha).trans hy) h

end OpSem.LCNF
