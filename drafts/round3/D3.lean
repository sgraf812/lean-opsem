import D2
open Lean
namespace OpSem.Conv
open OpSem.Contextual OpSem.LCNF
variable {Δ Δ' : Name → Option CDecl}

/-! ### Closedness of values -/
def ArgsClosed (e : Expr) : Prop := ∀ a ∈ Model.getAppArgs e, Closed 0 a

theorem Closed.args (h : Closed 0 e) : ArgsClosed e := by
  induction e with
  | app f a ihf _ =>
    intro x hx
    simp only [Model.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf h.1 x hx
    · exact h.2
  | _ => intro x hx; simp [Model.getAppArgs] at hx

theorem Closed.mkAppN (hf : Closed 0 f) (h : ∀ a ∈ as, Closed 0 a) : Closed 0 (Model.mkAppN f as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (f := .app f a) ⟨hf, h a (by simp)⟩ fun x hx => h x (by simp [hx])

structure DClosed (Δ : Name → Option CDecl) : Prop where
  defn : Δ c = some (.defn ps n b) → ∀ us, Closed 0 (Model.instantiateLevelParams ps us b)
  prim : Δ c = some (.prim n run) → (∀ a ∈ as, Closed 0 a) → run as = some x → Closed 0 x

theorem red_closed (hC : DClosed Δ) (hd : Δ c = some d) (he : Closed 0 e)
    (h : Delta d e x ∨ Iota d e x) : Closed 0 x := by
  rcases h with h | h
  · cases h with
    | defn => exact .mkAppN (hC.defn hd _) he.args
    | prim _ h => exact hC.prim hd he.args h
  · cases h with
    | ctor _ hm _ _ _ _ hx =>
      exact .mkAppN (he.args _ (List.mem_of_getElem? hx)) fun a ha =>
        (he.args _ (List.mem_of_getElem? hm)).args a (List.mem_of_mem_drop ha)
    | erased _ _ _ hx =>
      exact .mkAppN (he.args _ (List.mem_of_getElem? hx)) fun a ha => by
        rw [List.eq_of_mem_replicate ha]; trivial
    | lit _ _ _ hx =>
      have := he.args _ (List.mem_of_getElem? hx)
      split
      · exact this
      · exact ⟨this, trivial⟩

mutual
theorem Eval.closed (hC : DClosed Δ) : ∀ {e v}, Eval Δ e v → Closed 0 e → Closed 0 v
  | _, _, .erased, h | _, _, .lit, h | _, _, .sort, h | _, _, .forallE, h | _, _, .lam, h => h
  | _, _, .mdata h, hc => Eval.closed hC h hc
  | _, _, .letE h h', hc => Eval.closed hC h' (.instantiateAt (k := 0) (us := [_]) hc.2.2
      (by simpa using Eval.closed hC h hc.2.1))
  | _, _, .constErased _, _ => trivial
  | _, _, .constValue _ _, _ => trivial
  | _, _, .const hd h, hc => Call.closed hC h hd hc
  | _, _, .app h h', hc => Apply.closed hC h' (Eval.closed hC h hc.1) hc.2
  | _, _, .projErased _, _ => trivial
  | _, _, .proj h _ _ hi, hc => (Eval.closed hC h hc).args _ (List.mem_of_getElem? hi)
termination_by structural _ _ h => h
theorem Apply.closed (hC : DClosed Δ) : ∀ {f a v}, Apply Δ f a v → Closed 0 f → Closed 0 a → Closed 0 v
  | _, _, _, .beta h h', hf, ha => Eval.closed hC h' (.instantiateAt (k := 0) (us := [_]) hf.2
      (by simpa using Eval.closed hC h ha))
  | _, _, _, .erased _, _, _ => trivial
  | _, _, _, .value _ _ h _, hf, ha => ⟨hf, Arg.closed hC h ha⟩
  | _, _, _, .const _ hd h h', hf, ha => Call.closed hC h' hd ⟨hf, Arg.closed hC h ha⟩
termination_by structural _ _ _ h => h
theorem Arg.closed (hC : DClosed Δ) : ∀ {s a a'}, Arg Δ s a a' → Closed 0 a → Closed 0 a'
  | _, _, _, .strict h, ha => Eval.closed hC h ha
  | _, _, _, .lazy, ha => ha
termination_by structural _ _ _ h => h
theorem Call.closed (hC : DClosed Δ) : ∀ {d e v c}, Call Δ d e v → Δ c = some d → Closed 0 e → Closed 0 v
  | _, _, _, _, .delta h h', hd, hc => Eval.closed hC h' (red_closed hC hd hc (.inl h))
  | _, _, _, _, .iota h h', hd, hc => Eval.closed hC h' (red_closed hC hd hc (.inr h))
termination_by structural _ _ _ _ h => h
end

/-! ### Related values -/
theorem Convs.append (h : Convs Δ Δ' as as') (h' : Convs Δ Δ' bs bs') : Convs Δ Δ' (as ++ bs) (as' ++ bs') := by
  induction as generalizing as' with
  | nil => cases h; exact h'
  | cons a as ih => cases h with | cons ha h => exact .cons ha (ih h)

theorem Convs.length (h : Convs Δ Δ' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons ha h => simp [ih h]

theorem Convs.drop (h : Convs Δ Δ' as as') : Convs Δ Δ' (as.drop n) (as'.drop n) := by
  induction n generalizing as as' with
  | zero => simpa
  | succ n ih => cases h with
    | nil => simpa using .nil
    | cons _ h => simpa using ih h

theorem Convs.get {i : Nat} (h : Convs Δ Δ' as as') (hi : as[i]? = some a) :
    ∃ a', as'[i]? = some a' ∧ Conv Δ Δ' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons b as ih =>
    cases h with
    | cons ha h => cases i with
      | zero => cases hi; exact ⟨_, rfl, ha⟩
      | succ i => simpa using ih h (by simpa using hi)

theorem Convs.replicate : Convs Δ Δ' (List.replicate n ◾) (List.replicate n ◾) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .erased ih

theorem Conv.mkAppN (hf : Conv Δ Δ' f f') (h : Convs Δ Δ' as as') :
    Conv Δ Δ' (Model.mkAppN f as) (Model.mkAppN f' as') := by
  induction as generalizing f f' as' with
  | nil => cases h; exact hf
  | cons a as ih => cases h with | @cons _ a' _ _ ha h => exact ih (f := .app f a) (f' := .app f' a') (.app hf ha) h

theorem getAppFn_mkAppN_const : (Model.mkAppN (.const c us) as).getAppFn = .const c us :=
  Model.getAppFn_mkAppN.trans rfl

theorem getAppArgs_mkAppN_const : Model.getAppArgs (Model.mkAppN (.const c us) as) = as := by
  simp [Model.getAppArgs_mkAppN, Model.getAppArgs]

theorem not_value (hd : Δ c = some (.defn ps as.length b)) : ¬ Value Δ (Model.mkAppN (.const c us) as) := by
  intro h
  obtain ⟨d, h, hv⟩ := OpSem.LCNF.Value.valueAt h getAppFn_mkAppN_const
  rw [hd] at h; cases h
  simp [getAppArgs_mkAppN_const] at hv

theorem Conv.spine {us : List Level} (h : Conv Δ Δ' v v') (hv : Value Δ v) (hv' : Value Δ' v')
    (hfn : v.getAppFn = .const c us) :
    v'.getAppFn = .const c us ∧ Convs Δ Δ' (Model.getAppArgs v) (Model.getAppArgs v') := by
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

theorem Conv.lam_inv (h : Conv Δ Δ' v v') (hv' : Value Δ' v') (hv : v = .lam n t b bi) :
    ∃ n' t' b' bi', v' = .lam n' t' b' bi' ∧ Conv Δ Δ' b b' := by
  induction h with
  | lam h => cases hv; exact ⟨_, _, _, _, rfl, h⟩
  | red _ _ he _ ih => subst hv; cases he; exact ih hv' rfl
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv' (by assumption)
  | share | shareLam => cases hv'
  | delta => have := congrArg Expr.getAppFn hv; rw [getAppFn_mkAppN_const] at this; cases this
  | _ => cases hv

theorem Conv.erased_inv (h : Conv Δ Δ' v v') (hv' : Value Δ' v') (hv : v = ◾) : v' = ◾ := by
  induction h with
  | erased => rfl
  | red _ _ he _ ih => subst hv; cases he; exact ih hv' rfl
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv' (by assumption)
  | share | shareLam => cases hv'
  | delta => have := congrArg Expr.getAppFn hv; rw [getAppFn_mkAppN_const] at this; cases this
  | _ => cases hv

theorem Conv.lit_inv (h : Conv Δ Δ' v v') (hv' : Value Δ' v') (hv : v = .lit l) : v' = .lit l := by
  induction h with
  | lit => exact hv
  | red _ _ he _ ih => subst hv; cases he; exact ih hv' rfl
  | exp _ _ he _ ih => cases Eval.of_value hv' he; exact ih hv' (by assumption)
  | share | shareLam => cases hv'
  | delta => have := congrArg Expr.getAppFn hv; rw [getAppFn_mkAppN_const] at this; cases this
  | _ => cases hv

inductive DRel (Δ Δ' : Name → Option CDecl) : CDecl → CDecl → Prop
  | erased : DRel Δ Δ' .erased .erased
  | neutral : DRel Δ Δ' .neutral .neutral
  | defn : (∀ us, Conv Δ Δ' (Model.instantiateLevelParams ps us b) (Model.instantiateLevelParams ps us b')) →
      DRel Δ Δ' (.defn ps n b) (.defn ps n b')
  | ctor : DRel Δ Δ' (.ctor np nf) (.ctor np nf)
  | cases : DRel Δ Δ' (.cases np ni ks) (.cases np ni ks)
  | prim : (∀ as as' x, Convs Δ Δ' as as' → (∀ a ∈ as', Value Δ' a) → run as = some x →
      ∃ x', run' as' = some x' ∧ Conv Δ Δ' x x') → DRel Δ Δ' (.prim n run) (.prim n run')

def DConv (Δ Δ' : Name → Option CDecl) : Prop :=
  ∀ c d, Δ c = some d → ∃ d', Δ' c = some d' ∧ DRel Δ Δ' d d'

theorem DRel.strictAt (h : DRel Δ Δ' d d') : d'.strictAt i = d.strictAt i := by cases h <;> rfl
theorem DRel.valueAt (h : DRel Δ Δ' d d') : d'.valueAt i = d.valueAt i := by cases h <;> rfl

theorem Delta.conv (h : Delta d e x) (hD : DRel Δ Δ' d d') (hl : Model.getAppLevels e = Model.getAppLevels e')
    (hs : Convs Δ Δ' (Model.getAppArgs e) (Model.getAppArgs e'))
    (hr : ∀ i w, d.strictAt i = true → (Model.getAppArgs e')[i]? = some w → Value Δ' w) :
    ∃ x', Delta d' e' x' ∧ Conv Δ Δ' x x' := by
  cases h with
  | defn hn => cases hD with
    | defn hb => exact ⟨_, .defn (hs.length ▸ hn), .mkAppN (hl ▸ hb _) hs⟩
  | prim hn hx => cases hD with
    | prim hb =>
      obtain ⟨x', h, hc⟩ := hb _ _ _ hs (fun a ha => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
        exact hr i a rfl hi) hx
      exact ⟨x', .prim (hs.length ▸ hn) h, hc⟩

theorem Iota.conv (h : Iota d e x) (hD : DRel Δ Δ' d d')
    (hs : Convs Δ Δ' (Model.getAppArgs e) (Model.getAppArgs e'))
    (hr₀ : ∀ i w, d.strictAt i = true → (Model.getAppArgs e)[i]? = some w → Value Δ w)
    (hr : ∀ i w, d.strictAt i = true → (Model.getAppArgs e')[i]? = some w → Value Δ' w) :
    ∃ x', Iota d' e' x' ∧ Conv Δ Δ' x x' := by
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

/-! ### Simulation -/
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
def Below (Δ Δ' : Name → Option CDecl) (N : Nat) : Prop :=
  ∀ m < N, ∀ e e₁ v, Conv Δ Δ' e e₁ → EvalN Δ m e v → Closed 0 e → Closed 0 e₁ →
    ∃ v₁, Eval Δ' e₁ v₁ ∧ Conv Δ Δ' v v₁

theorem CallN.sim (hC : DClosed Δ) (hC' : DClosed Δ') (hN : Below Δ Δ' N) (hi : i < N)
    (h : CallN Δ i d e v) (hd : Δ c = some d) (hd' : Δ' c = some d') (hD : DRel Δ Δ' d d')
    (hl : Model.getAppLevels e = Model.getAppLevels e')
    (hs : Convs Δ Δ' (Model.getAppArgs e) (Model.getAppArgs e')) (hr₀ : Ready Δ d e) (hr : Ready Δ' d' e')
    (hc : Closed 0 e) (hc' : Closed 0 e') : ∃ v', Call Δ' d' e' v' ∧ Conv Δ Δ' v v' := by
  have hr := fun i w hi hw => Ready.arg hr (j := i) (w := w) hw (hD.strictAt.trans hi)
  cases h with
  | delta h hx =>
    obtain ⟨x', h', hcx⟩ := Delta.conv h hD hl hs hr
    obtain ⟨v', hv', hcv⟩ := hN _ hi _ _ _ hcx hx (red_closed hC hd hc (.inl h)) (red_closed hC' hd' hc' (.inl h'))
    exact ⟨v', .delta h' hv', hcv⟩
  | iota h hx =>
    obtain ⟨x', h', hcx⟩ := Iota.conv h hD hs (fun i w hi hw => Ready.arg hr₀ hw hi) hr
    obtain ⟨v', hv', hcv⟩ := hN _ hi _ _ _ hcx hx (red_closed hC hd hc (.inr h)) (red_closed hC' hd' hc' (.inr h'))
    exact ⟨v', .iota h' hv', hcv⟩

theorem ArgN.sim (hN : Below Δ Δ' N) (hi : i < N) (h : ArgN Δ i s a va) (ha : Conv Δ Δ' a a')
    (hc : Closed 0 a) (hc' : Closed 0 a') : ∃ va', Arg Δ' s a' va' ∧ Conv Δ Δ' va va' := by
  cases h with
  | strict h => obtain ⟨v, h, hv⟩ := hN _ hi _ _ _ ha h hc hc'; exact ⟨v, .strict h, hv⟩
  | lazy => exact ⟨_, .lazy, ha⟩

theorem closed_inst (hb : Closed 1 b) (hu : Closed 0 u) : Closed 0 (Model.instantiateAt [u] 0 b) :=
  .instantiateAt (us := [u]) hb (by simpa)

theorem ApplyN.sim (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ') (hN : Below Δ Δ' N) (hi : i < N)
    (h : ApplyN Δ i vf a v) (hf : Conv Δ Δ' vf vf') (hv : Value Δ vf) (hv' : Value Δ' vf') (ha : Conv Δ Δ' a a')
    (hcf : Closed 0 vf) (hcf' : Closed 0 vf') (hca : Closed 0 a) (hca' : Closed 0 a') :
    ∃ v', Apply Δ' vf' a' v' ∧ Conv Δ Δ' v v' := by
  cases h with
  | beta h₁ h₂ =>
    obtain ⟨n', t', b', bi', rfl, hb⟩ := hf.lam_inv hv' rfl
    obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ ha h₁ hca hca'
    have c := Eval.closed hC h₁.eval hca
    have c' := Eval.closed hC' hva hca'
    obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ (hb.subst hcv c c' 0) h₂ (closed_inst hcf.2 c) (closed_inst hcf'.2 c')
    exact ⟨v', .beta hva hv', h⟩
  | erased h =>
    cases hf.erased_inv hv' rfl
    obtain ⟨va', hva, _⟩ := hN _ hi _ _ _ ha h hca hca'
    exact ⟨_, .erased hva, .erased⟩
  | value hfn hd h hval =>
    obtain ⟨hfn', hs⟩ := hf.spine hv hv' hfn
    obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
    obtain ⟨va', hva, hcv⟩ := h.sim hN hi ha hca hca'
    rw [← hD.strictAt, hs.length] at hva
    rw [← hD.valueAt, hs.length] at hval
    exact ⟨_, .value hfn' hd' hva hval, .app hf hcv⟩
  | const hfn hd h hc =>
    obtain ⟨hfn', hs⟩ := hf.spine hv hv' hfn
    obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
    obtain ⟨va', hva, hcv⟩ := h.sim hN (by omega) ha hca hca'
    rw [← hD.strictAt, hs.length] at hva
    obtain ⟨v', h', hv''⟩ := hc.sim (e' := .app vf' va') hC hC' hN (by omega) hd hd' hD
      ((Model.getAppLevels_eq hfn).trans (Model.getAppLevels_eq hfn').symm) (hs.append (.cons hcv .nil))
      (.app hv hfn hd (Contextual.Arg.value h.arg)) (.app hv' hfn' hd' (Contextual.Arg.value hva))
      ⟨hcf, Arg.closed hC h.arg hca⟩ ⟨hcf', Arg.closed hC' hva hca'⟩
    exact ⟨v', .const hfn' hd' hva h', hv''⟩

/-- The head of an application spine is evaluated first. -/
theorem EvalN.head : ∀ {as : List Expr} {n f v}, EvalN Δ n (Model.mkAppN f as) v →
    ∃ i u, i ≤ n ∧ EvalN Δ i f u ∧ ∀ j g, EvalN Δ j g u → EvalN Δ (n - i + j) (Model.mkAppN g as) v
  | [], n, f, v, h => ⟨n, v, Nat.le_refl _, h, fun j g hg => by simpa [Model.mkAppN] using hg⟩
  | a :: as, n, f, v, h => by
    obtain ⟨i, u, hi, hu, hk⟩ := EvalN.head (f := .app f a) (as := as) h
    cases hu with
    | @app i₁ _ w j₁ _ _ h₁ h₂ =>
      refine ⟨i₁, w, by omega, h₁, fun j g hg => ?_⟩
      have := hk _ (.app g a) (.app hg h₂)
      rwa [show n - (i₁ + j₁ + 1) + (j + j₁ + 1) = n - i₁ + j by omega] at this

/-- β-reduction of a spine. -/
theorem EvalN.lams : ∀ {xs as b n v}, as.length = xs.length → EvalN Δ n (Model.mkAppN (lams xs b) as) v →
    ∃ ws m, ws.length = as.length ∧ m ≤ n ∧ EvalN Δ m (instN ws b) v ∧
      ∀ (i : Nat) a w, as[i]? = some a → ws[i]? = some w → ∃ k, k < n ∧ EvalN Δ k a w
  | [], [], _, n, _, _, h => ⟨[], n, rfl, Nat.le_refl _, h, by simp⟩
  | (_, _, _) :: xs, a :: as, b, n, v, hl, h => by
    have hl : as.length = xs.length := by simpa using hl
    obtain ⟨i, u, hi, hu, hk⟩ := EvalN.head (f := .app _ a) (as := as) h
    cases hu with
    | app h₁ h₂ =>
      cases h₁
      cases h₂ with
      | value hfn | const hfn => simp [Expr.getAppFn] at hfn
      | @beta i₁ _ w j₁ _ _ _ _ _ h₁ h₂ =>
        have h := hk _ _ h₂
        have e : ∀ xs k, Model.instantiateAt [w] k (Conv.lams xs b) =
            Conv.lams (xs.zipIdx k |>.map fun x => (x.1.1, Model.instantiateAt [w] x.2 x.1.2.1, x.1.2.2))
              (Model.instantiateAt [w] (k + xs.length) b) := by
          intro xs
          induction xs with
          | nil => intro k; rfl
          | cons x xs ih => intro k; obtain ⟨n, t, bi⟩ := x; simp [Conv.lams, Model.instantiateAt, ih, Nat.add_assoc, Nat.add_comm 1]
        rw [show Model.instantiate1 (Conv.lams xs b) w = Model.instantiateAt [w] 0 (Conv.lams xs b) from rfl, e] at h
        obtain ⟨ws, m, hlen, hm, hv, hargs⟩ := EvalN.lams (by simpa using hl) h
        refine ⟨w :: ws, m, by simp [hlen], by omega, ?_, ?_⟩
        · simpa [instN, hlen, hl] using hv
        · intro i a' w' ha hw
          cases i with
          | zero => simp at ha hw; subst ha hw; exact ⟨i₁, by omega, h₁⟩
          | succ i =>
            obtain ⟨k, hk, h⟩ := hargs i a' w' (by simpa using ha) (by simpa using hw)
            exact ⟨k, by omega, h⟩

theorem EvalN.partial (hd : Δ c = some (.defn ps N b)) : ∀ (as : List Expr) {n v}, as.length < N →
    EvalN Δ n (Model.mkAppN (.const c us) as) v →
    ∃ ws, v = Model.mkAppN (.const c us) ws ∧ ws.length = as.length ∧
      ∀ (i : Nat) a w, as[i]? = some a → ws[i]? = some w → ∃ k, k ≤ n ∧ EvalN Δ k a w := by
  intro as
  induction as using list_snoc_induction with
  | nil =>
    intro n v hl h
    cases h with
    | constErased h => rw [hd] at h; cases h
    | constValue => exact ⟨[], rfl, rfl, by simp⟩
    | const h h' =>
      rw [hd] at h; cases h
      cases h' with
      | delta h => cases h with | defn h => simp [Model.getAppArgs] at h; simp at hl; omega
      | iota h => cases h
  | snoc as a ih =>
    intro n v hl h
    simp at hl
    rw [Model.mkAppN_snoc] at h
    cases h with
    | @app i₁ _ _ j₁ _ _ h₁ h₂ =>
      obtain ⟨ws, hbase, hlen, hargs⟩ := ih (by omega) h₁
      have hfin : ∀ {i : List Expr} {w k}, EvalN Δ k a w → k ≤ i₁ + j₁ + 1 → i = (ws ++ [w]) → ∀ (j : Nat) a' w', (as ++ [a])[j]? = some a' → i[j]? = some w' →
          ∃ k, k ≤ i₁ + j₁ + 1 ∧ EvalN Δ k a' w' := by
        intro i w k hk hkn hi j a' w' h h'
        subst hi
        by_cases hj : j < as.length
        · rw [List.getElem?_append_left hj] at h
          rw [List.getElem?_append_left (by omega)] at h'
          obtain ⟨k, hk, h⟩ := hargs j a' w' h h'
          exact ⟨k, by omega, h⟩
        · rw [List.getElem?_append_right (by omega)] at h h'
          rw [hlen] at h'
          cases hj' : j - as.length with
          | zero => simp [hj'] at h h'; subst h h'; exact ⟨k, hkn, hk⟩
          | succ => simp [hj'] at h
      cases h₂ with
      | erased =>
        have := congrArg Expr.getAppFn hbase; rw [getAppFn_mkAppN_const] at this; cases this
      | beta =>
        have := congrArg Expr.getAppFn hbase; rw [getAppFn_mkAppN_const] at this; cases this
      | value hfn h ha =>
        subst hbase
        rw [getAppFn_mkAppN_const] at hfn; cases hfn
        rw [hd] at h; cases h
        cases ha with
        | strict ha => exact ⟨ws ++ [_], (Model.mkAppN_snoc ..).symm, by simp [hlen], hfin ha (by omega) rfl⟩
      | const hfn h ha hc =>
        subst hbase
        rw [getAppFn_mkAppN_const] at hfn; cases hfn
        rw [hd] at h; cases h
        cases hc with
        | delta h => cases h with | defn h => simp [Model.getAppArgs, getAppArgs_mkAppN_const] at h; omega
        | iota h => cases h

/-- Evaluation of a saturated constant evaluates the arguments and then the body. -/
theorem EvalN.unfold {as : List Expr} (hd : Δ c = some (.defn ps as.length b))
    (h : EvalN Δ n (Model.mkAppN (.const c us) as) v) :
    ∃ ws m, ws.length = as.length ∧ m < n ∧
      EvalN Δ m (Model.mkAppN (Model.instantiateLevelParams ps us b) ws) v ∧
      ∀ (i : Nat) a w, as[i]? = some a → ws[i]? = some w → ∃ k, k < n ∧ EvalN Δ k a w := by
  rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
  · cases h with
    | constErased h => rw [hd] at h; cases h
    | constValue h h' => rw [hd] at h; cases h; simp at h'
    | const h h' =>
      rw [hd] at h; cases h
      cases h' with
      | iota h => cases h
      | delta h hx => cases h; exact ⟨[], _, rfl, Nat.lt_succ_self _, hx, by simp⟩
  · simp only [List.concat_eq_append] at h hd ⊢
    rw [Model.mkAppN_snoc] at h
    cases h with
    | app h₁ h₂ =>
      obtain ⟨ws, hbase, hlen, hargs⟩ := h₁.partial hd as (by simp)
      cases h₂ with
      | erased => have := congrArg Expr.getAppFn hbase; rw [getAppFn_mkAppN_const] at this; cases this
      | beta => have := congrArg Expr.getAppFn hbase; rw [getAppFn_mkAppN_const] at this; cases this
      | value hfn h ha hv =>
        subst hbase
        rw [getAppFn_mkAppN_const] at hfn; cases hfn
        rw [hd] at h; cases h
        simp [getAppArgs_mkAppN_const, hlen] at hv
      | const hfn h ha hc =>
        subst hbase
        rw [getAppFn_mkAppN_const] at hfn; cases hfn
        rw [hd] at h; cases h
        cases ha with
        | strict ha =>
        cases hc with
        | iota h => cases h
        | delta h hx =>
          cases h
          refine ⟨ws ++ [_], _, by simp [hlen], ?_, by
            simpa [Model.getAppArgs, getAppArgs_mkAppN_const, Model.getAppLevels, Model.getAppLevels_eq getAppFn_mkAppN_const] using hx, ?_⟩
          · omega
          · intro j a' w' h h'
            by_cases hj : j < as.length
            · rw [List.getElem?_append_left hj] at h
              rw [List.getElem?_append_left (by omega)] at h'
              obtain ⟨k, hk, h⟩ := hargs j a' w' h h'
              exact ⟨k, by omega, h⟩
            · rw [List.getElem?_append_right (by omega)] at h h'
              rw [hlen] at h'
              cases hj' : j - as.length with
              | zero => simp [hj'] at h h'; subst h h'; exact ⟨_, by omega, ha⟩
              | succ => simp [hj'] at h

theorem Closed.of_mkAppN : ∀ {as : List Expr} {f}, Closed k (Model.mkAppN f as) → Closed k f ∧ ∀ a ∈ as, Closed k a
  | [], _, h => ⟨h, by simp⟩
  | a :: as, f, h => by
    obtain ⟨h₁, h₂⟩ := Closed.of_mkAppN (f := .app f a) (as := as) h
    exact ⟨h₁.1, by simpa using ⟨h₁.2, h₂⟩⟩

theorem Closed.instN : ∀ {as : List Expr} {b}, Closed as.length b → (∀ a ∈ as, Closed 0 a) → Closed 0 (Conv.instN as b)
  | [], _, h, _ => h
  | a :: as, b, h, ha => Closed.instN (as := as)
      (.instantiateAt (us := [a]) h (by simpa using ha a (by simp))) fun x hx => ha x (by simp [hx])

theorem Conv.substN : ∀ {as as' : List Expr} {b b'}, as'.length = as.length → Conv Δ Δ' b b' →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Conv Δ Δ' a a') →
    (∀ a ∈ as, Closed 0 a) → (∀ a ∈ as', Closed 0 a) → Conv Δ Δ' (Conv.instN as b) (Conv.instN as' b')
  | [], [], _, _, _, h, _, _, _ => h
  | a :: as, a' :: as', b, b', hl, h, ha, hc, hc' => by
    have hl : as'.length = as.length := by simpa using hl
    simp only [Conv.instN]
    rw [hl]
    exact Conv.substN hl (h.subst (ha 0 _ _ rfl rfl) (hc _ (by simp)) (hc' _ (by simp)) _)
      (fun i x x' h h' => ha (i + 1) x x' (by simpa using h) (by simpa using h'))
      (fun x hx => hc x (by simp [hx])) (fun x hx => hc' x (by simp [hx]))

theorem sim (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ') :
    ∀ N H e e₁, Conv Δ Δ' e e₁ → ∀ n v, n ≤ N → lets e₁ ≤ H → EvalN Δ n e v → Closed 0 e → Closed 0 e₁ →
      ∃ v₁, Eval Δ' e₁ v₁ ∧ Conv Δ Δ' v v₁ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
  have hN : Below Δ Δ' N := fun m hm e e₁ v h he hc hc' =>
    ihN m hm (lets e₁) e e₁ h m v (Nat.le_refl _) (Nat.le_refl _) he hc hc'
  intro H
  induction H using Nat.strongRecOn with
  | ind H ihH =>
  intro e e₁ h
  induction h with
  | bvar => intro n v _ _ he; cases he
  | erased => intro n v _ _ he _ _; cases he; exact ⟨_, .erased, .erased⟩
  | lit => intro n v _ _ he _ _; cases he; exact ⟨_, .lit, .lit⟩
  | sort => intro n v _ _ he _ _; cases he; exact ⟨_, .sort, .sort⟩
  | forallE => intro n v _ _ he _ _; cases he; exact ⟨_, .forallE, .forallE⟩
  | lam hb => intro n v _ _ he _ _; cases he; exact ⟨_, .lam, .lam hb⟩
  | const =>
    intro n v hn _ he hc hc'
    cases he with
    | constErased hd =>
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      cases hD; exact ⟨_, .constErased hd', .erased⟩
    | constValue hd hv =>
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      exact ⟨_, .constValue hd' (hD.valueAt.trans hv), .const⟩
    | const hd h =>
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      obtain ⟨v', h', hv⟩ := h.sim (e' := .const _ _) hC hC' hN (by omega) hd hd' hD rfl .nil (.const hd) (.const hd') hc hc'
      exact ⟨v', .const hd' h', hv⟩
  | app hf ha _ _ =>
    intro n v hn _ he hc hc'
    cases he with
    | app h₁ h₂ =>
      obtain ⟨vf', hvf, hcf⟩ := hN _ (by omega) _ _ _ hf h₁ hc.1 hc'.1
      obtain ⟨v', h, hv⟩ := h₂.sim hC hC' hΔ hN (by omega) hcf (Contextual.Eval.value h₁.eval)
        (Contextual.Eval.value hvf) ha (Eval.closed hC h₁.eval hc.1) (Eval.closed hC' hvf hc'.1) hc.2 hc'.2
      exact ⟨v', .app hvf h, hv⟩
  | letE hv hb _ _ =>
    intro n v hn _ he hc hc'
    cases he with
    | letE h₁ h₂ =>
      obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ hv h₁ hc.2.1 hc'.2.1
      have c := Eval.closed hC h₁.eval hc.2.1
      have c' := Eval.closed hC' hva hc'.2.1
      obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ (hb.subst hcv c c' 0) h₂ (closed_inst hc.2.2 c) (closed_inst hc'.2.2 c')
      exact ⟨v', .letE hva hv', h⟩
  | mdata h _ =>
    intro n v hn _ he hc hc'
    cases he with
    | mdata he =>
      obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ h he hc hc'
      exact ⟨v', .mdata hv', h⟩
  | proj h _ =>
    intro n v hn _ he hc hc'
    cases he with
    | projErased he =>
      obtain ⟨v', hv', h⟩ := hN _ (by omega) _ _ _ h he hc hc'
      cases h.erased_inv (Contextual.Eval.value hv') rfl
      exact ⟨_, .projErased hv', .erased⟩
    | proj he hfn hd hi =>
      obtain ⟨vs', hv', h⟩ := hN _ (by omega) _ _ _ h he hc hc'
      obtain ⟨hfn', hs⟩ := h.spine (Contextual.Eval.value he.eval) (Contextual.Eval.value hv') hfn
      obtain ⟨d', hd', hD⟩ := hΔ _ _ hd
      cases hD
      obtain ⟨w, hw, hcw⟩ := hs.get hi
      exact ⟨w, .proj hv' hfn' hd' hw, hcw⟩
  | red _ hcv he' _ ih =>
    intro n v hn hl he hc hc'
    cases Eval.det he.eval he'
    obtain ⟨m, hm, h⟩ := he.result
    exact ih m _ (by omega) hl h hcv hc'
  | exp _ hcv he' _ ih =>
    intro n v hn hl he hc hc'
    have hval := Contextual.Eval.value he'
    obtain ⟨v', h, hv⟩ := ih n v hn (by simp [lets_value hval]) he hc hcv
    cases Eval.of_value hval h
    exact ⟨_, he', hv⟩
  | beta hs hb ha _ _ =>
    intro n v hn _ he hc hc'
    cases he with
    | app h₁ h₂ =>
      cases h₁
      cases h₂ with
      | beta h₁ h₂ =>
        have ca' := hs [] [] .nil hc
        obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ ha h₁ hc.2 ca'
        have c := Eval.closed hC h₁.eval hc.2
        exact hN _ (by omega) _ _ _ (hb.subst (.exp ca' (Eval.closed hC' hva ca') hva hcv) c ca' 0) h₂
          (closed_inst hc.1.2 c) hc'
      | value hfn | const hfn => simp [Expr.getAppFn] at hfn
  | zeta hs hb ha _ _ =>
    intro n v hn _ he hc hc'
    cases he with
    | letE h₁ h₂ =>
      have ca' := hs [] [] .nil hc
      obtain ⟨va', hva, hcv⟩ := hN _ (by omega) _ _ _ ha h₁ hc.2.1 ca'
      have c := Eval.closed hC h₁.eval hc.2.1
      exact hN _ (by omega) _ _ _ (hb.subst (.exp ca' (Eval.closed hC' hva ca') hva hcv) c ca' 0) h₂
        (closed_inst hc.2.2 c) hc'
  | @delta c ps body us xs b b' as as' hd hb hn hn' hcb hbb has hs _ _ =>
    intro n v hle _ he hc hc'
    have ca := (Closed.of_mkAppN hc).2
    have ca' : ∀ a ∈ as', Closed 0 a := fun a h => hs a h [] [] .nil hc
    obtain ⟨ws, m, hlen, hm, he, hargs⟩ := he.unfold hd
    rw [hb] at he
    obtain ⟨us, m', hlen', hm', he, hargs'⟩ := he.lams (hlen.trans hn)
    have key : ∀ (i : Nat) (u : Expr), us[i]? = some u → Closed 0 u ∧ ∀ a', as'[i]? = some a' → Conv Δ Δ' u a' := by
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
      obtain ⟨va, hva, hcv⟩ := hN _ (by omega) _ _ _ (has i _ _ h₂ ha') h₃ (ca _ (List.mem_of_getElem? h₂)) c'
      exact .exp c' (Eval.closed hC' hva c') hva hcv
    have cu : ∀ u ∈ us, Closed 0 u := fun u hu => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hu; exact (key i u hi).1
    exact hN _ (by omega) _ _ _ (.substN (by omega) hbb (fun i u a' h h' => (key i u h).2 a' h') cu ca') he
      (.instN (by rwa [hlen', hlen]) cu) hc'
  | share hb hneed hbb hss _ _ =>
    intro n v hn hl he hc hc'
    obtain ⟨cs, hneed⟩ := hneed [] hc
    obtain ⟨m, w, hm, hw⟩ := hneed n v he
    obtain ⟨w', hw', hcw⟩ := hN m (by omega) _ _ _ hss hw cs hc'.2.1
    have c := Eval.closed hC hw.eval cs
    have c' := Eval.closed hC' hw' hc'.2.1
    obtain ⟨v', hv', h⟩ := ihH _ (by simp only [lets] at hl; exact hl) _ _
      (hbb.subst (.red cs c hw.eval hcw) cs c' 0) n v hn (Nat.le_of_eq (lets_inst c' (lets_value (Contextual.Eval.value hw')))) he hc (closed_inst hc'.2.2 c')
    exact ⟨v', .letE hw' hv', h⟩
  | shareLam hs hbb hss _ _ =>
    intro n v hn hl he hc hc'
    have cs := hs [] [] .nil hc
    obtain ⟨v', hv', h⟩ := ihH _ (by simp only [lets] at hl; exact hl) _ _
      (hbb.subst (.lam hss) cs hc'.2.1 0) n v hn (Nat.le_of_eq (lets_inst hc'.2.1 rfl)) he hc (closed_inst hc'.2.2 hc'.2.1)
    exact ⟨v', .letE .lam hv', h⟩

/-- Correctness of a program transformation that `Conv` covers, for literal results. -/
theorem sim_lit (hC : DClosed Δ) (hC' : DClosed Δ') (hΔ : DConv Δ Δ') (h : Conv Δ Δ' e e₁)
    (hc : Closed 0 e) (hc' : Closed 0 e₁) (he : Eval Δ e (.lit l)) : Eval Δ' e₁ (.lit l) := by
  obtain ⟨n, hn⟩ := EvalN.of he
  obtain ⟨v, hv, h⟩ := sim hC hC' hΔ n _ e e₁ h n _ (Nat.le_refl _) (Nat.le_refl _) hn hc hc'
  cases h.lit_inv (Contextual.Eval.value hv) rfl
  exact hv

#print axioms sim
#print axioms sim_lit
end OpSem.Conv
