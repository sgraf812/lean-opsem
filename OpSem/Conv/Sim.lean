import OpSem.Conv.Rel
open Lean Relation OpSem.Contextual

namespace OpSem.Conv

variable {Δ Δ' : Name → Option CDecl} {R : Expr → Prop}

theorem Convs.append (h : Convs Δ Δ' R as as') (h' : Convs Δ Δ' R bs bs') : Convs Δ Δ' R (as ++ bs) (as' ++ bs') := by
  induction as generalizing as' with
  | nil => cases h; exact h'
  | cons a as ih => cases h with | cons ha h => exact .cons ha (ih h)

theorem Convs.length (h : Convs Δ Δ' R as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons ha h => simp [ih h]

theorem Convs.drop (h : Convs Δ Δ' R as as') : Convs Δ Δ' R (as.drop n) (as'.drop n) := by
  induction n generalizing as as' with
  | zero => simpa
  | succ n ih => cases h with
    | nil => simpa using .nil
    | cons _ h => simpa using ih h

theorem Convs.get {i : Nat} (h : Convs Δ Δ' R as as') (hi : as[i]? = some a) :
    ∃ a', as'[i]? = some a' ∧ Conv Δ Δ' R a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons b as ih =>
    cases h with
    | cons ha h => cases i with
      | zero => cases hi; exact ⟨_, rfl, ha⟩
      | succ i => simpa using ih h (by simpa using hi)

theorem Convs.replicate : Convs Δ Δ' R (List.replicate n ◾) (List.replicate n ◾) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .mvar ih

theorem Conv.mkAppN (hf : Conv Δ Δ' R f f') (h : Convs Δ Δ' R as as') :
    Conv Δ Δ' R (Model.mkAppN f as) (Model.mkAppN f' as') := by
  induction as generalizing f f' as' with
  | nil => cases h; exact hf
  | cons a as ih => cases h with | @cons _ a' _ _ ha h => exact ih (f := .app f a) (f' := .app f' a') (.app hf ha) h

theorem Conv.spine {us : List Level} (h : Conv Δ Δ' R v v') (hv : Value Δ v) (hv' : Value Δ' v')
    (hfn : v.getAppFn = .const c us) :
    v'.getAppFn = .const c us ∧ Convs Δ Δ' R (Model.getAppArgs v) (Model.getAppArgs v') := by
  induction h with
  | const => exact ⟨hfn, .nil⟩
  | app _ ha ih _ =>
    cases hv with
    | app hu => cases hv' with
      | app hu' =>
        obtain ⟨h₁, h₂⟩ := ih hu hu' hfn
        exact ⟨h₁, h₂.append (.cons ha .nil)⟩
  | red _ _ he _ ih => cases Eval.of_value hv he; exact ih hv hv' hfn
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv hv' hfn
  | zeta => cases hv
  | beta => simp [Expr.getAppFn] at hfn
  | share | shareLam => cases hv'
  | delta hd => exact absurd hv (not_value hd)
  | mdata | proj | letE => cases hv
  | _ => first | (simp [Expr.getAppFn] at hfn; done) | (simp at hfn)

theorem Conv.lam_inv (h : Conv Δ Δ' R v v') (hv' : Value Δ' v') (hv : v = .lam n t b bi) :
    ∃ n' t' b' bi', v' = .lam n' t' b' bi' ∧ Conv Δ Δ' R b b' := by
  induction h with
  | lam h => cases hv; exact ⟨_, _, _, _, rfl, h⟩
  | red _ _ he _ ih => subst hv; cases he; exact ih hv' rfl
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv' (by assumption)
  | share | shareLam => cases hv'
  | delta => have := congrArg Expr.getAppFn hv; rw [getAppFn_mkAppN_const] at this; cases this
  | _ => cases hv

theorem Conv.erased_inv (h : Conv Δ Δ' R v v') (hv' : Value Δ' v') (hv : v = ◾) : v' = ◾ := by
  induction h with
  | mvar => exact hv
  | red _ _ he _ ih => subst hv; cases he; exact ih hv' rfl
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv' (by assumption)
  | share | shareLam => cases hv'
  | delta => have := congrArg Expr.getAppFn hv; rw [getAppFn_mkAppN_const] at this; cases this
  | _ => cases hv

theorem Conv.lit_inv (h : Conv Δ Δ' R v v') (hv' : Value Δ' v') (hv : v = .lit l) : v' = .lit l := by
  induction h with
  | lit => exact hv
  | red _ _ he _ ih => subst hv; cases he; exact ih hv' rfl
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv' (by assumption)
  | share | shareLam => cases hv'
  | delta => have := congrArg Expr.getAppFn hv; rw [getAppFn_mkAppN_const] at this; cases this
  | _ => cases hv

inductive DRel (Δ Δ' : Name → Option CDecl) (R : Expr → Prop) : CDecl → CDecl → Prop
  | erased : DRel Δ Δ' R .erased .erased
  | neutral : DRel Δ Δ' R .neutral .neutral
  | defn : (∀ us, Conv Δ Δ' R (Model.instantiateLevelParams ps us b) (Model.instantiateLevelParams ps us b')) →
      DRel Δ Δ' R (.defn ps n b) (.defn ps n b')
  | ctor : DRel Δ Δ' R (.ctor np nf) (.ctor np nf)
  | cases : DRel Δ Δ' R (.cases np ni ks) (.cases np ni ks)
  | prim : (∀ as as' x, Convs Δ Δ' R as as' → (∀ a ∈ as', Value Δ' a) → run as = some x →
      ∃ x', run' as' = some x' ∧ Conv Δ Δ' R x x') → DRel Δ Δ' R (.prim n run) (.prim n run')

def DConv (Δ Δ' : Name → Option CDecl) (R : Expr → Prop) : Prop :=
  ∀ c d, Δ c = some d → ∃ d', Δ' c = some d' ∧ DRel Δ Δ' R d d'

theorem DRel.strictAt (h : DRel Δ Δ' R d d') : d'.strictAt i = d.strictAt i := by cases h <;> rfl
theorem DRel.valueAt (h : DRel Δ Δ' R d d') : d'.valueAt i = d.valueAt i := by cases h <;> rfl

theorem Delta.conv (h : Delta d e x) (hD : DRel Δ Δ' R d d') (hl : Model.getAppLevels e = Model.getAppLevels e')
    (hs : Convs Δ Δ' R (Model.getAppArgs e) (Model.getAppArgs e'))
    (hr : ∀ i w, d.strictAt i = true → (Model.getAppArgs e')[i]? = some w → Value Δ' w) :
    ∃ x', Delta d' e' x' ∧ Conv Δ Δ' R x x' := by
  cases h with
  | defn hn => cases hD with
    | defn hb => exact ⟨_, .defn (hs.length ▸ hn), .mkAppN (hl ▸ hb _) hs⟩
  | prim hn hx => cases hD with
    | prim hb =>
      obtain ⟨x', h, hc⟩ := hb _ _ _ hs (fun a ha => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
        exact hr i a rfl hi) hx
      exact ⟨x', .prim (hs.length ▸ hn) h, hc⟩

theorem Iota.conv (h : Iota d e x) (hD : DRel Δ Δ' R d d')
    (hs : Convs Δ Δ' R (Model.getAppArgs e) (Model.getAppArgs e'))
    (hr₀ : ∀ i w, d.strictAt i = true → (Model.getAppArgs e)[i]? = some w → Value Δ w)
    (hr : ∀ i w, d.strictAt i = true → (Model.getAppArgs e')[i]? = some w → Value Δ' w) :
    ∃ x', Iota d' e' x' ∧ Conv Δ Δ' R x x' := by
  cases h with
  | ctor hn hm hk hj hnf hsat hx =>
    cases hD
    obtain ⟨vm', hm', hc⟩ := hs.get hm
    obtain ⟨x', hx', hcx⟩ := hs.get hx
    obtain ⟨hk', hsp⟩ := hc.spine (hr₀ _ _ (by simp [CDecl.strictAt]) hm) (hr _ _ (by simp [CDecl.strictAt]) hm') hk
    exact ⟨_, .ctor (hs.length ▸ hn) hm' hk' hj hnf (hsp.length ▸ hsat) hx', .mkAppN hcx hsp.drop⟩
  | erased hn hm hk hx =>
    cases hD
    obtain ⟨vm', hm', hc⟩ := hs.get hm
    obtain ⟨x', hx', hcx⟩ := hs.get hx
    cases hc.erased_inv (hr _ _ (by simp [CDecl.strictAt]) hm') rfl
    exact ⟨_, .erased (hs.length ▸ hn) hm' hk hx', .mkAppN hcx .replicate⟩
  | lit hn hm hk hx =>
    cases hD
    obtain ⟨vm', hm', hc⟩ := hs.get hm
    obtain ⟨x', hx', hcx⟩ := hs.get hx
    cases hc.lit_inv (hr _ _ (by simp [CDecl.strictAt]) hm') rfl
    refine ⟨_, .lit (hs.length ▸ hn) hm' hk hx', ?_⟩
    split
    · exact hcx
    · exact .app hcx .lit

def lets : Expr → Nat
  | .letE _ _ _ b _ => lets b + 1
  | _ => 0

theorem lets_value (h : Value Δ v) : lets v = 0 := by cases h <;> rfl

theorem lets_inst (hc : Closed 0 u) (hu : lets u = 0) : ∀ {b k}, lets (Model.instantiateAt [u] k b) = lets b := by
  intro b
  induction b with
  | bvar i =>
    intro k; simp only [Model.instantiateAt]
    split
    · rfl
    · cases i - k with
      | zero => simp [hc.lift, hu, lets]
      | succ => rfl
  | letE _ _ _ _ _ _ _ ih => intro k; simp [Model.instantiateAt, lets, ih]
  | _ => intro k; rfl

/-- Evaluations of cost less than `N` are simulated. -/
def Below (Δ Δ' : Name → Option CDecl) (R : Expr → Prop) (N : Nat) : Prop :=
  ∀ m < N, ∀ e e₁ v, Conv Δ Δ' R e e₁ → EvalN Δ m e v → R e → Closed 0 e → Closed 0 e₁ →
    ∃ v₁, Eval Δ' e₁ v₁ ∧ Conv Δ Δ' R v v₁

theorem CallN.sim (hC : DClosed Δ) (hC' : DClosed Δ') (hN : Below Δ Δ' R N) (hi : i < N)
    (h : CallN Δ i d e v) (hd : Δ c = some d) (hd' : Δ' c = some d') (hD : DRel Δ Δ' R d d')
    (hl : Model.getAppLevels e = Model.getAppLevels e')
    (hs : Convs Δ Δ' R (Model.getAppArgs e) (Model.getAppArgs e')) (hr₀ : Ready Δ d e) (hr : Ready Δ' d' e')
    (hRx : ∀ x, Delta d e x ∨ Iota d e x → R x)
    (hc : Closed 0 e) (hc' : Closed 0 e') : ∃ v', Call Δ' d' e' v' ∧ Conv Δ Δ' R v v' := by
  have hr := fun i w hi hw => Ready.arg hr (j := i) (w := w) hw (hD.strictAt.trans hi)
  cases h with
  | delta h hx =>
    obtain ⟨x', h', hcx⟩ := Delta.conv h hD hl hs hr
    obtain ⟨v', hv', hcv⟩ := hN _ hi _ _ _ hcx hx (hRx _ (.inl h)) (red_closed hC hd hc (.inl h)) (red_closed hC' hd' hc' (.inl h'))
    exact ⟨v', .delta h' hv', hcv⟩
  | iota h hx =>
    obtain ⟨x', h', hcx⟩ := Iota.conv h hD hs (fun i w hi hw => Ready.arg hr₀ hw hi) hr
    obtain ⟨v', hv', hcv⟩ := hN _ hi _ _ _ hcx hx (hRx _ (.inr h)) (red_closed hC hd hc (.inr h)) (red_closed hC' hd' hc' (.inr h'))
    exact ⟨v', .iota h' hv', hcv⟩

theorem ArgN.sim (hN : Below Δ Δ' R N) (hi : i < N) (h : ArgN Δ i s a va) (ha : Conv Δ Δ' R a a')
    (hRa : s = true → R a)
    (hc : Closed 0 a) (hc' : Closed 0 a') : ∃ va', Arg Δ' s a' va' ∧ Conv Δ Δ' R va va' := by
  cases h with
  | strict h => obtain ⟨v, h, hv⟩ := hN _ hi _ _ _ ha h (hRa rfl) hc hc'; exact ⟨v, .strict h, hv⟩
  | lazy => exact ⟨_, .lazy, ha⟩

theorem ApplyN.sim (hR : Run Δ R) (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ' R) (hN : Below Δ Δ' R N) (hi : i < N)
    (hRf : R (.app f a)) (hef : Eval Δ f vf) (h : ApplyN Δ i vf a v) (hf : Conv Δ Δ' R vf vf') (hv : Value Δ vf) (hv' : Value Δ' vf') (ha : Conv Δ Δ' R a a')
    (hcf : Closed 0 vf) (hcf' : Closed 0 vf') (hca : Closed 0 a) (hca' : Closed 0 a') :
    ∃ v', Apply Δ' vf' a' v' ∧ Conv Δ Δ' R v v' := by
  cases h with
  | beta h₁ h₂ =>
    obtain ⟨n', t', b', bi', rfl, hb⟩ := hf.lam_inv hv' rfl
    obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ ha h₁ (hR.sub hRf (.argLam hef)) hca hca'
    have c := Eval.closed hC h₁.eval hca
    have c' := Eval.closed hC' hva hca'
    obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ (hb.subst hcv c c' 0) h₂
      (hR.sub hRf (.beta hef h₁.eval)) (closed_inst hcf.2 c) (closed_inst hcf'.2 c')
    exact ⟨v', .beta hva hv', h⟩
  | erased h =>
    cases hf.erased_inv hv' rfl
    obtain ⟨va', hva, _⟩ := hN _ hi _ _ _ ha h (hR.sub hRf (.argErased hef)) hca hca'
    exact ⟨_, .erased hva, .mvar⟩
  | value hfn hd h hval =>
    obtain ⟨hfn', hs⟩ := hf.spine hv hv' hfn
    obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
    obtain ⟨va', hva, hcv⟩ := ArgN.sim hN hi h ha (fun hs => hR.sub hRf (.argStrict hef hfn hd hs)) hca hca'
    rw [← hD.strictAt, hs.length] at hva
    rw [← hD.valueAt, hs.length] at hval
    exact ⟨_, .value hfn' hd' hva hval, .app hf hcv⟩
  | const hfn hd h hc =>
    obtain ⟨hfn', hs⟩ := hf.spine hv hv' hfn
    obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
    obtain ⟨va', hva, hcv⟩ := ArgN.sim hN (by omega) h ha (fun hs => hR.sub hRf (.argStrict hef hfn hd hs)) hca hca'
    rw [← hD.strictAt, hs.length] at hva
    obtain ⟨v', h', hv''⟩ := CallN.sim (e' := .app vf' va') hC hC' hN (by omega) hc hd hd' hD
      ((Model.getAppLevels_eq hfn).trans (Model.getAppLevels_eq hfn').symm) (hs.append (.cons hcv .nil))
      (.app hv hfn hd (Contextual.Arg.value h.arg)) (.app hv' hfn' hd' (Contextual.Arg.value hva))
      (fun x hx => hR.sub hRf (.red hef hfn hd h.arg hx))
      ⟨hcf, Arg.closed hC h.arg hca⟩ ⟨hcf', Arg.closed hC' hva hca'⟩
    exact ⟨v', .const hfn' hd' hva h', hv''⟩

theorem Conv.substN : ∀ {as as' : List Expr} {b b'}, as'.length = as.length → Conv Δ Δ' R b b' →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Conv Δ Δ' R a a') →
    (∀ a ∈ as, Closed 0 a) → (∀ a ∈ as', Closed 0 a) → Conv Δ Δ' R (instN as b) (instN as' b')
  | [], [], _, _, _, h, _, _, _ => h
  | a :: as, a' :: as', b, b', hl, h, ha, hc, hc' => by
    have hl : as'.length = as.length := by simpa using hl
    simp only [instN]
    rw [hl]
    exact Conv.substN hl (h.subst (ha 0 _ _ rfl rfl) (hc _ (by simp)) (hc' _ (by simp)) _)
      (fun i x x' h h' => ha (i + 1) x x' (by simpa using h) (by simpa using h'))
      (fun x hx => hc x (by simp [hx])) (fun x hx => hc' x (by simp [hx]))

theorem sim (hR : Run Δ R) (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ' R) :
    ∀ N H e e₁, Conv Δ Δ' R e e₁ → ∀ n v, n ≤ N → lets e₁ ≤ H → EvalN Δ n e v → R e → Closed 0 e → Closed 0 e₁ →
      ∃ v₁, Eval Δ' e₁ v₁ ∧ Conv Δ Δ' R v v₁ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
  have hN : Below Δ Δ' R N := fun m hm e e₁ v h he hr hc hc' =>
    ihN m hm (lets e₁) e e₁ h m v (Nat.le_refl _) (Nat.le_refl _) he hr hc hc'
  intro H
  induction H using Nat.strongRecOn with
  | ind H ihH =>
  intro e e₁ h
  induction h with
  | bvar => intro n v _ _ he; cases he
  | fvar => intro n v _ _ he; cases he
  | mvar => intro n v _ _ he _ _ _; cases he; exact ⟨_, .erased, .mvar⟩
  | lit => intro n v _ _ he _ _ _; cases he; exact ⟨_, .lit, .lit⟩
  | sort => intro n v _ _ he _ _ _; cases he; exact ⟨_, .sort, .sort⟩
  | forallE => intro n v _ _ he _ _ _; cases he; exact ⟨_, .forallE, .forallE⟩
  | lam hb => intro n v _ _ he _ _ _; cases he; exact ⟨_, .lam, .lam hb⟩
  | const =>
    intro n v hn _ he hr hc hc'
    cases he with
    | constErased hd =>
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      cases hD; exact ⟨_, .constErased hd', .mvar⟩
    | constValue hd hv =>
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      exact ⟨_, .constValue hd' (hD.valueAt.trans hv), .const⟩
    | const hd h =>
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      obtain ⟨v', h', hv⟩ := CallN.sim (e' := .const _ _) hC hC' hN (by omega) h hd hd' hD rfl .nil (.const hd) (.const hd')
        (fun x hx => hR.sub hr (.const hd hx)) hc hc'
      exact ⟨v', .const hd' h', hv⟩
  | app hf ha _ _ =>
    intro n v hn _ he hr hc hc'
    cases he with
    | app h₁ h₂ =>
      obtain ⟨vf', hvf, hcf⟩ := hN _ (by omega) _ _ _ hf h₁ (hR.sub hr .fn) hc.1 hc'.1
      obtain ⟨v', h, hv⟩ := ApplyN.sim hR hC hC' hΔ hN (by omega) hr h₁.eval h₂ hcf (Contextual.Eval.value h₁.eval)
        (Contextual.Eval.value hvf) ha (Eval.closed hC h₁.eval hc.1) (Eval.closed hC' hvf hc'.1) hc.2 hc'.2
      exact ⟨v', .app hvf h, hv⟩
  | letE hv hb _ _ =>
    intro n v hn _ he hr hc hc'
    cases he with
    | letE h₁ h₂ =>
      obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ hv h₁ (hR.sub hr .letV) hc.2.1 hc'.2.1
      have c := Eval.closed hC h₁.eval hc.2.1
      have c' := Eval.closed hC' hva hc'.2.1
      obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ (hb.subst hcv c c' 0) h₂
        (hR.sub hr (.letB h₁.eval)) (closed_inst hc.2.2 c) (closed_inst hc'.2.2 c')
      exact ⟨v', .letE hva hv', h⟩
  | mdata h _ =>
    intro n v hn _ he hr hc hc'
    cases he with
    | mdata he =>
      obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ h he (hR.sub hr .mdata) hc hc'
      exact ⟨v', .mdata hv', h⟩
  | proj h _ =>
    intro n v hn _ he hr hc hc'
    cases he with
    | projErased he =>
      obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ h he (hR.sub hr .proj) hc hc'
      cases h.erased_inv (Contextual.Eval.value hv') rfl
      exact ⟨_, .projErased hv', .mvar⟩
    | proj he hfn hd hsat hi =>
      obtain ⟨vs', hv', h⟩ := hN _ (by omega) _ _ _ h he (hR.sub hr .proj) hc hc'
      obtain ⟨hfn', hs⟩ := h.spine (Contextual.Eval.value he.eval) (Contextual.Eval.value hv') hfn
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      cases hD
      obtain ⟨w, hw, hcw⟩ := hs.get hi
      exact ⟨w, .proj hv' hfn' hd' (hs.length ▸ hsat) hw, hcw⟩
  | red _ hcv he' _ ih =>
    intro n v hn hl he hr hc hc'
    cases Eval.det he.eval he'
    obtain ⟨m, hm, h⟩ := he.result
    exact ih m _ (by omega) hl h (hR.value hr he') hcv hc'
  | exp _ hcv he' _ ih =>
    intro n v hn hl he hr hc hc'
    have hval := Contextual.Eval.value he'
    obtain ⟨v', h, hv⟩ := ih n v hn (by simp [lets_value hval]) he hr hc hcv
    cases Eval.of_value hval h
    exact ⟨_, he', hv⟩
  | beta hs hb ha _ _ =>
    intro n v hn _ he hr hc hc'
    cases he with
    | app h₁ h₂ =>
      cases h₁
      cases h₂ with
      | beta h₁ h₂ =>
        have ca' := hs [] [] .nil hc
        obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ ha h₁ (hR.sub hr (.argLam .lam)) hc.2 ca'
        have c := Eval.closed hC h₁.eval hc.2
        exact hN _ (by omega) _ _ _ (hb.subst (.exp ca' (Eval.closed hC' hva ca') hva hcv) c ca' 0) h₂
          (hR.sub hr (.beta .lam h₁.eval)) (closed_inst hc.1.2 c) hc'
      | value hfn | const hfn => simp [Expr.getAppFn] at hfn
  | zeta hs hb ha _ _ =>
    intro n v hn _ he hr hc hc'
    cases he with
    | letE h₁ h₂ =>
      have ca' := hs [] [] .nil hc
      obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ ha h₁ (hR.sub hr .letV) hc.2.1 ca'
      have c := Eval.closed hC h₁.eval hc.2.1
      exact hN _ (by omega) _ _ _ (hb.subst (.exp ca' (Eval.closed hC' hva ca') hva hcv) c ca' 0) h₂
        (hR.sub hr (.letB h₁.eval)) (closed_inst hc.2.2 c) hc'
  | @delta c ps body us xs b b' as as' hd hb hn hn' hcb hbb has hs _ _ =>
    intro n v hle _ he hr hc hc'
    rw [← instN_eq] at hc' ⊢
    have ca := (Closed.of_mkAppN hc).2
    have ca' : ∀ a ∈ as', Closed 0 a := fun a h => hs a h [] [] .nil hc
    have hra := fun a h => hR.trans hr (Sub.args hd as (Nat.le_refl _) he.eval a h)
    have he₀ := he.eval
    obtain ⟨ws, m, hlen, hm, he, hargs⟩ := he.unfold hd
    have hrb := hR.sub hr (Sub.unfold hd hlen he₀ fun i a w h h' => by
      obtain ⟨_, _, h⟩ := hargs i a w h h'; exact h.eval)
    rw [hb] at he hrb
    have he₁ := he.eval
    obtain ⟨us, m', hlen', hm', he, hargs'⟩ := he.lams (hlen.trans hn)
    have e : us = ws := List.ext_getElem hlen' fun i h₁ h₂ => by
      obtain ⟨_, _, h⟩ := hargs i as[i] ws[i] (by simp) (by simp)
      obtain ⟨_, _, h'⟩ := hargs' i ws[i] us[i] (by simp) (by simp)
      exact Eval.of_value (Contextual.Eval.value h.eval) h'.eval
    have key : ∀ (i : Nat) (u : Expr), us[i]? = some u → Closed 0 u ∧ ∀ a', as'[i]? = some a' → Conv Δ Δ' R u a' := by
      intro i u hu
      have hi := (List.getElem?_eq_some_iff.1 hu).1
      have h₁ : ws[i]? = some ws[i] := List.getElem?_eq_getElem (by omega)
      have h₂ : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
      obtain ⟨k, hk, h₃⟩ := hargs i _ _ h₂ h₁
      obtain ⟨_, _, h₄⟩ := hargs' i _ _ h₁ hu
      have cw := Eval.closed hC h₃.eval (ca _ (List.mem_of_getElem? h₂))
      cases Eval.of_value (Contextual.Eval.value h₃.eval) h₄.eval
      refine ⟨cw, fun a' ha' => ?_⟩
      have c' := ca' _ (List.mem_of_getElem? ha')
      obtain ⟨va, hva, hcv⟩ := hN _ (by omega) _ _ _ (has i _ _ h₂ ha') h₃
        (hra _ (List.mem_of_getElem? h₂)) (ca _ (List.mem_of_getElem? h₂)) c'
      exact .exp c' (Eval.closed hC' hva c') hva hcv
    have cu : ∀ u ∈ us, Closed 0 u := fun u hu => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hu; exact (key i u hi).1
    have hrb : R (instN us b) := by
      rw [e, instN_eq]
      refine ((Eval.lams_beta (by omega) (fun w hw => ?_) he₁).2 (hR.good hrb)).1
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
      have := (List.getElem?_eq_some_iff.1 hi).1
      obtain ⟨_, _, h⟩ := hargs i as[i] w (by simp) hi
      exact Contextual.Eval.value h.eval
    exact hN _ (by omega) _ _ _ (.substN (by omega) hbb (fun i u a' h h' => (key i u h).2 a' h') cu ca') he hrb
      (.instN (by rwa [hlen', hlen]) cu) hc'
  | share hb hneed hbb hss _ _ =>
    intro n v hn hl he hr hc hc'
    have hs := hneed [] v hr hc he.eval
    have cs := Sub.closed_trans hC hs hc
    obtain ⟨m, w, hm, hw⟩ := Sub.evalN_trans hs he
    obtain ⟨w', hw', hcw⟩ := hN m (by omega) _ _ _ hss hw (hR.trans hr hs) cs hc'.2.1
    have c := Eval.closed hC hw.eval cs
    have c' := Eval.closed hC' hw' hc'.2.1
    obtain ⟨v', hv', h⟩ := ihH _ (by simp only [lets] at hl; exact hl) _ _
      (hbb.subst (.red cs c hw.eval hcw) cs c' 0) n v hn (Nat.le_of_eq (lets_inst c' (lets_value (Contextual.Eval.value hw')))) he hr hc (closed_inst hc'.2.2 c')
    exact ⟨v', .letE hw' hv', h⟩
  | shareLam hs hbb hss _ _ =>
    intro n v hn hl he hr hc hc'
    have cs := hs [] [] .nil hc
    obtain ⟨v', hv', h⟩ := ihH _ (by simp only [lets] at hl; exact hl) _ _
      (hbb.subst (.lam hss) cs hc'.2.1 0) n v hn (Nat.le_of_eq (lets_inst hc'.2.1 rfl)) he hr hc (closed_inst hc'.2.2 hc'.2.1)
    exact ⟨v', .letE .lam hv', h⟩

theorem Eval.conv (hR : Run Δ R) (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ' R) (he : Eval Δ e v)
    (h : Conv Δ Δ' R e e₁) (hr : R e) (hc : Closed 0 e) (hc' : Closed 0 e₁) :
    ∃ v₁, Eval Δ' e₁ v₁ ∧ Conv Δ Δ' R v v₁ := by
  obtain ⟨n, hn⟩ := EvalN.of he
  exact sim hR hC hC' hΔ n _ e e₁ h n _ (Nat.le_refl _) (Nat.le_refl _) hn hr hc hc'

theorem Eval.conv_lit (hR : Run Δ R) (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ' R) (h : Conv Δ Δ' R e e₁) (hr : R e)
    (hc : Closed 0 e) (hc' : Closed 0 e₁) (he : Eval Δ e (.lit l)) : Eval Δ' e₁ (.lit l) := by
  obtain ⟨v, hv, h⟩ := Eval.conv hR hC hC' hΔ he h hr hc hc'
  cases h.lit_inv (Contextual.Eval.value hv) rfl
  exact hv

end OpSem.Conv
