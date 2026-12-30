import OpSem.BigStep.Sub
open Lean Relation OpSem.Contextual

namespace OpSem.Conv

def substs (σs : List (List Expr × Nat)) (e : Expr) : Expr :=
  σs.foldl (fun e s => Model.instantiateAt s.1 s.2 e) e

/-- Each terminating evaluation of a closed instance of `e` in the run `R` evaluates that instance of `t`. -/
def Needs (Δ : Name → Option CDecl) (R : Expr → Prop) (t e : Expr) : Prop :=
  ∀ σs v, R (substs σs e) → Closed 0 (substs σs e) → Eval Δ (substs σs e) v →
    TransGen (Sub Δ) (substs σs t) (substs σs e)

inductive Same : List (List Expr × Nat) → List (List Expr × Nat) → Prop
  | nil : Same [] []
  | cons : Closed 0 u → Closed 0 u' → Same σs σs' → Same (([u], k) :: σs) (([u'], k) :: σs')

/-- Each substitution that closes `e` closes `t`. -/
def Scoped (t e : Expr) : Prop :=
  ∀ σs σs', Same σs σs' → Closed 0 (substs σs e) → Closed 0 (substs σs' t)

theorem substs_closed (h : Closed 0 e) : substs σs e = e := by
  induction σs with
  | nil => rfl
  | cons σ σs ih => simpa only [substs, List.foldl_cons, h.inst (Nat.zero_le _)] using ih

theorem Scoped.closed (h : Closed 0 t) : Scoped t e := fun _ _ _ _ => by rwa [substs_closed h]

theorem Needs.closed (ht : Closed 0 t) (he : Closed 0 e)
    (h : ∀ v, R e → Eval Δ e v → TransGen (Sub Δ) t e) : Needs Δ R t e := fun _ _ => by
  rw [substs_closed ht, substs_closed he]; exact fun hR _ => h _ hR

def NotVar (b : Expr) : Prop := ∀ i, b ≠ .bvar i

section
variable (Δ Δ' : Name → Option CDecl) (R : Expr → Prop)

/-- `Conv e e₁`: `e₁` computes what `e` computes, up to the time at which closed subterms are evaluated.
`R` holds of the source expressions that the run evaluates. -/
inductive Conv : Expr → Expr → Prop
  | bvar : Conv (.bvar i) (.bvar i)
  | fvar : Conv (.fvar x) (.fvar x)
  | mvar : Conv (.mvar m) (.mvar m)
  | lit : Conv (.lit l) (.lit l)
  | sort : Conv (.sort u) (.sort u)
  | const : Conv (.const c us) (.const c us)
  | forallE : Conv (.forallE n t b bi) (.forallE n' t' b' bi')
  | app : Conv f f' → Conv a a' → Conv (.app f a) (.app f' a')
  | lam : Conv b b' → Conv (.lam n t b bi) (.lam n' t' b' bi')
  | letE : Conv v v' → Conv b b' → Conv (.letE n t v b nd) (.letE n' t' v' b' nd')
  | mdata : Conv e e' → Conv (.mdata m e) (.mdata m' e')
  | proj : Conv e e' → Conv (.proj S i e) (.proj S i e')
  /-- The target holds the value of a subterm that the source evaluates again. -/
  | red : Closed 0 e → Closed 0 v → Eval Δ e v → Conv v e₁ → Conv e e₁
  /-- The target evaluates a subterm again of which the source holds the value. -/
  | exp : Closed 0 e₁ → Closed 0 v₁ → Eval Δ' e₁ v₁ → Conv e v₁ → Conv e e₁
  /-- β-reduction with an unevaluated argument. -/
  | beta : Scoped a' (.app (.lam n t b bi) a) → Conv b b' → Conv a a' →
      Conv (.app (.lam n t b bi) a) (Model.instantiateAt [a'] 0 b')
  | zeta : Scoped a' (.letE n t a b nd) → Conv b b' → Conv a a' →
      Conv (.letE n t a b nd) (Model.instantiateAt [a'] 0 b')
  /-- Unfolding of a saturated constant, with unevaluated arguments. -/
  | delta {as as' : List Expr} : Δ c = some (.defn ps as.length body) →
      Model.instantiateLevelParams ps us body = Model.lams xs b →
      as.length = xs.length → as'.length = as.length → Closed as.length b → Conv b b' →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Conv a a') →
      (∀ a' ∈ as', Scoped a' (Model.mkAppN (.const c us) as)) →
      Conv (Model.mkAppN (.const c us) as) (Model.instantiate b' as'.reverse)
  /-- Sharing of a subterm `s` that `b[s]` evaluates. -/
  | share : NotVar b → Needs Δ R s (Model.instantiateAt [s] 0 b) → Conv b b' → Conv s s' →
      Conv (Model.instantiateAt [s] 0 b) (.letE n t s' b' nd)
  /-- Sharing of a function. -/
  | shareLam : Scoped (.lam n t s bi) (Model.instantiateAt [.lam n t s bi] 0 b) → Conv b b' → Conv s s' →
      Conv (Model.instantiateAt [.lam n t s bi] 0 b) (.letE m u (.lam n' t' s' bi') b' nd)

inductive Convs : List Expr → List Expr → Prop
  | nil : Convs [] []
  | cons : Conv Δ Δ' R a a' → Convs as as' → Convs (a :: as) (a' :: as')
end

variable {Δ Δ' : Name → Option CDecl} {R : Expr → Prop}

theorem NotVar.inst (h : NotVar b) : NotVar (Model.instantiateAt us k b) := by
  intro i; cases b with
  | bvar j => exact absurd rfl (h j)
  | _ => simp [Model.instantiateAt]

theorem Needs.inst (h : Needs Δ R t e) :
    Needs Δ R (Model.instantiateAt us k t) (Model.instantiateAt us k e) := fun σs => h ((us, k) :: σs)

theorem Scoped.inst (h : Scoped t e) (hu : Closed 0 u) (hu' : Closed 0 u') :
    Scoped (Model.instantiateAt [u'] k t) (Model.instantiateAt [u] k e) :=
  fun σs σs' hs => h (([u], k) :: σs) (([u'], k) :: σs') (.cons hu hu' hs)

theorem inst_inst₀ {us : List Expr} (hu : ∀ u ∈ us, Closed 0 u) (k : Nat) (t b : Expr) :
    Model.instantiateAt us k (Model.instantiateAt [t] 0 b) =
      Model.instantiateAt [Model.instantiateAt us k t] 0 (Model.instantiateAt us (k + 1) b) := by
  simpa using inst_inst (j := 0) (k := k) (t := t) (b := b) hu

theorem Conv.subst (h : Conv Δ Δ' R e e') (hv : Conv Δ Δ' R u u') (hu : Closed 0 u) (hu' : Closed 0 u') :
    ∀ k, Conv Δ Δ' R (Model.instantiateAt [u] k e) (Model.instantiateAt [u'] k e') := by
  have hus : ∀ w ∈ [u], Closed 0 w := by simpa
  have hus' : ∀ w ∈ [u'], Closed 0 w := by simpa
  induction h with
  | @bvar i =>
    intro k
    simp only [Model.instantiateAt]
    split
    · exact .bvar
    · cases i - k with
      | zero => simpa [hu.lift, hu'.lift] using hv
      | succ => exact .bvar
  | fvar => intro k; exact .fvar
  | mvar => intro k; exact .mvar
  | lit => intro k; exact .lit
  | sort => intro k; exact .sort
  | const => intro k; exact .const
  | forallE => intro k; exact .forallE
  | app _ _ ih₁ ih₂ => intro k; exact .app (ih₁ k) (ih₂ k)
  | lam _ ih => intro k; exact .lam (ih _)
  | letE _ _ ih₁ ih₂ => intro k; exact .letE (ih₁ k) (ih₂ _)
  | mdata _ ih => intro k; exact .mdata (ih k)
  | proj _ ih => intro k; exact .proj (ih k)
  | red hc hcv he _ ih =>
    intro k
    have := ih k
    rw [hcv.inst (Nat.zero_le _)] at this
    rw [hc.inst (Nat.zero_le _)]
    exact .red hc hcv he this
  | exp hc hcv he _ ih =>
    intro k
    have := ih k
    rw [hcv.inst (Nat.zero_le _)] at this
    rw [hc.inst (Nat.zero_le _)]
    exact .exp hc hcv he this
  | beta hs _ _ ih₁ ih₂ => intro k; rw [inst_inst₀ hus']; exact .beta (hs.inst hu hu') (ih₁ _) (ih₂ k)
  | zeta hs _ _ ih₁ ih₂ => intro k; rw [inst_inst₀ hus']; exact .zeta (hs.inst hu hu') (ih₁ _) (ih₂ k)
  | @delta c ps body us xs b b' as as' hd hb hn hn' hc _ _ hs ih₁ ih₂ =>
    intro k
    have ih := ih₁ (as.length + k)
    rw [hc.inst (by omega)] at ih
    rw [← instN_eq, inst_instN hus', inst_mkAppN, hn', instN_eq]
    have hf : Model.instantiateAt [u] k (.const c us) = .const c us := rfl
    refine .delta (by simpa using hd) hb (by simpa using hn) (by simp [hn']) (by simpa using hc) ih ?_ ?_
    · intro i a a' h h'
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h h'
      obtain ⟨a, h, rfl⟩ := h
      obtain ⟨a', h', rfl⟩ := h'
      exact ih₂ _ _ _ h h' k
    · intro a₁ h₁
      obtain ⟨a₂, h₂, rfl⟩ := List.mem_map.1 h₁
      have := (hs a₂ h₂).inst (k := k) hu hu'
      rwa [inst_mkAppN] at this
  | share hb hn _ _ ih₁ ih₂ =>
    intro k
    have hn := hn.inst (us := [u]) (k := k)
    rw [inst_inst₀ hus] at hn ⊢
    exact .share hb.inst hn (ih₁ _) (ih₂ k)
  | shareLam hs _ _ ih₁ ih₂ =>
    intro k
    have hs := hs.inst (k := k) hu hu
    rw [inst_inst₀ hus] at hs ⊢
    exact .shareLam hs (ih₁ _) (ih₂ _)

end OpSem.Conv
