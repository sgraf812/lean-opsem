import OpSem.BigStep.Correct
import OpSem.Contextual.Equiv
import OpSem.LCNF.Beta
open Lean

namespace OpSem.Howe

variable {Δ : Name → Option CDecl}

inductive All2 (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as bs}, All2 R as bs → All2 S as bs
  | _, _, .nil => .nil
  | _, _, .cons hr hrs => .cons (h _ _ hr) (hrs.imp h)

theorem All2.trans {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (h : ∀ a b c, R a b → S b c → T a c) :
    ∀ {as bs cs}, All2 R as bs → All2 S bs cs → All2 T as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 hs1, .cons h2 hs2 => .cons (h _ _ _ h1 h2) (hs1.trans h hs2)

theorem All2.length {R : α → β → Prop} : ∀ {as bs}, All2 R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg Nat.succ h.length

theorem All2.of_get {R : α → β → Prop} : ∀ {as bs}, as.length = bs.length →
    (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → R a b) → All2 R as bs
  | [], [], _, _ => .nil
  | a :: as, b :: bs, hl, h =>
    .cons (h 0 a b rfl rfl) (All2.of_get (Nat.succ.inj hl) fun i x y hx hy => h (i + 1) x y hx hy)

theorem All2.get {R : α → β → Prop} : ∀ {as bs}, All2 R as bs →
    ∀ {i : Nat} {a b}, as[i]? = some a → bs[i]? = some b → R a b
  | _, _, .cons hr _, 0, _, _, rfl, rfl => hr
  | _, _, .cons _ hrs, i + 1, _, _, ha, hb => hrs.get ha hb

theorem All2.get_left {R : α → β → Prop} : ∀ {as bs}, All2 R as bs →
    ∀ {i : Nat} {a}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b
  | _, _, .cons hr _, 0, _, rfl => ⟨_, rfl, hr⟩
  | _, _, .cons _ hrs, i + 1, _, ha => hrs.get_left ha

theorem All2.drop {R : α → β → Prop} : ∀ {n as bs}, All2 R as bs → All2 R (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | _ + 1, _, _, .cons _ h => h.drop

theorem All2.append {R : α → β → Prop} : ∀ {as bs cs ds}, All2 R as bs → All2 R cs ds →
    All2 R (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h1 hs1, h2 => .cons h1 (hs1.append h2)

/-- `ClosedAt k e`: every loose `bvar i` in `e` satisfies `i < k`. -/
def ClosedAt (k : Nat) : Expr → Prop
  | .bvar i => i < k
  | .app f a => ClosedAt k f ∧ ClosedAt k a
  | .lam _ t b _ => ClosedAt k t ∧ ClosedAt (k + 1) b
  | .forallE _ t b _ => ClosedAt k t ∧ ClosedAt (k + 1) b
  | .letE _ t v b _ => ClosedAt k t ∧ ClosedAt k v ∧ ClosedAt (k + 1) b
  | .mdata _ e => ClosedAt k e
  | .proj _ _ e => ClosedAt k e
  | _ => True

abbrev Closed (e : Expr) : Prop := ClosedAt 0 e

theorem ClosedAt.mono {e : Expr} : ∀ {k k' : Nat}, k ≤ k' → ClosedAt k e → ClosedAt k' e := by
  induction e with
  | bvar i => intro k k' hk h; exact Nat.lt_of_lt_of_le h hk
  | app f a ihf iha => intro k k' hk ⟨h1, h2⟩; exact ⟨ihf hk h1, iha hk h2⟩
  | lam _ t b _ iht ihb =>
    intro k k' hk ⟨h1, h2⟩; exact ⟨iht hk h1, ihb (Nat.add_le_add_right hk 1) h2⟩
  | forallE _ t b _ iht ihb =>
    intro k k' hk ⟨h1, h2⟩; exact ⟨iht hk h1, ihb (Nat.add_le_add_right hk 1) h2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro k k' hk ⟨h1, h2, h3⟩; exact ⟨iht hk h1, ihv hk h2, ihb (Nat.add_le_add_right hk 1) h3⟩
  | mdata _ e ih => intro k k' hk h; exact ih hk h
  | proj _ _ e ih => intro k k' hk h; exact ih hk h
  | _ => intro _ _ _ _; trivial

theorem ClosedAt.instantiateAt_eq {vs : List Expr} {e : Expr} :
    ∀ {k}, ClosedAt k e → Model.instantiateAt vs k e = e := by
  induction e with
  | bvar i => intro k h; simp only [Model.instantiateAt, ClosedAt] at h ⊢; simp [h]
  | app f a ihf iha => intro k ⟨h1, h2⟩; simp [Model.instantiateAt, ihf h1, iha h2]
  | lam _ t b _ iht ihb => intro k ⟨h1, h2⟩; simp [Model.instantiateAt, iht h1, ihb h2]
  | forallE _ t b _ iht ihb => intro k ⟨h1, h2⟩; simp [Model.instantiateAt, iht h1, ihb h2]
  | letE _ t v b _ iht ihv ihb =>
    intro k ⟨h1, h2, h3⟩; simp [Model.instantiateAt, iht h1, ihv h2, ihb h3]
  | mdata _ e ih => intro k h; simp [Model.instantiateAt, ih h]
  | proj _ _ e ih => intro k h; simp [Model.instantiateAt, ih h]
  | _ => intro _ _; rfl

theorem ClosedAt.liftLooseBVars_eq {d : Nat} {e : Expr} :
    ∀ {k}, ClosedAt k e → Model.liftLooseBVars k d e = e := by
  induction e with
  | bvar i => intro k h; simp only [ClosedAt] at h; simp [Model.liftLooseBVars, show ¬ k ≤ i by omega]
  | app f a ihf iha => intro k ⟨h1, h2⟩; simp [Model.liftLooseBVars, ihf h1, iha h2]
  | lam _ t b _ iht ihb => intro k ⟨h1, h2⟩; simp [Model.liftLooseBVars, iht h1, ihb h2]
  | forallE _ t b _ iht ihb => intro k ⟨h1, h2⟩; simp [Model.liftLooseBVars, iht h1, ihb h2]
  | letE _ t v b _ iht ihv ihb =>
    intro k ⟨h1, h2, h3⟩; simp [Model.liftLooseBVars, iht h1, ihv h2, ihb h3]
  | mdata _ e ih => intro k h; simp [Model.liftLooseBVars, ih h]
  | proj _ _ e ih => intro k h; simp [Model.liftLooseBVars, ih h]
  | _ => intro _ _; rfl

theorem ClosedAt.instantiateAt {vs : List Expr} (hvs : ∀ u ∈ vs, Closed u) {e : Expr} :
    ∀ {k}, ClosedAt (k + vs.length) e → ClosedAt k (Model.instantiateAt vs k e) := by
  induction e with
  | bvar i =>
    intro k h
    simp only [ClosedAt] at h
    simp only [Model.instantiateAt]
    split
    · assumption
    · have hi : i - k < vs.length := by omega
      simp only [List.getElem?_eq_getElem hi]
      have hc : Closed vs[i - k] := hvs _ (List.getElem_mem hi)
      rw [hc.liftLooseBVars_eq]
      exact hc.mono (Nat.zero_le k)
  | app f a ihf iha => intro k ⟨h1, h2⟩; exact ⟨ihf h1, iha h2⟩
  | lam _ t b _ iht ihb =>
    intro k ⟨h1, h2⟩; exact ⟨iht h1, ihb (by rw [Nat.add_right_comm]; exact h2)⟩
  | forallE _ t b _ iht ihb =>
    intro k ⟨h1, h2⟩; exact ⟨iht h1, ihb (by rw [Nat.add_right_comm]; exact h2)⟩
  | letE _ t v b _ iht ihv ihb =>
    intro k ⟨h1, h2, h3⟩; exact ⟨iht h1, ihv h2, ihb (by rw [Nat.add_right_comm]; exact h3)⟩
  | mdata _ e ih => intro k h; exact ih h
  | proj _ _ e ih => intro k h; exact ih h
  | _ => intro _ _; trivial

theorem Closed.getAppArgs : ∀ {e}, Closed e → ∀ a ∈ Model.getAppArgs e, Closed a
  | .app f a, ⟨hf, ha⟩, x, hx => by
    simp [Model.getAppArgs] at hx
    rcases hx with hx | rfl
    · exact Closed.getAppArgs hf x hx
    · exact ha
  | .bvar _, _, _, hx | .fvar _, _, _, hx | .mvar _, _, _, hx | .sort _, _, _, hx
  | .const _ _, _, _, hx | .lam _ _ _ _, _, _, hx | .forallE _ _ _ _, _, _, hx
  | .letE _ _ _ _ _, _, _, hx | .lit _, _, _, hx | .mdata _ _, _, _, hx | .proj _ _ _, _, _, hx => by
    simp [Model.getAppArgs] at hx

theorem Closed.mkAppN : ∀ {f as}, Closed f → (∀ a ∈ as, Closed a) → Closed (Model.mkAppN f as)
  | _, [], hf, _ => hf
  | f, a :: as, hf, has =>
    Closed.mkAppN (f := .app f a) ⟨hf, has a (by simp)⟩ fun x hx => has x (by simp [hx])

theorem ClosedAt.instantiateLevelParams {ps us} {e : Expr} :
    ∀ {k}, ClosedAt k e → ClosedAt k (Model.instantiateLevelParams ps us e) := by
  induction e with
  | bvar _ => intro k h; exact h
  | app _ _ ihf iha => intro k ⟨h1, h2⟩; exact ⟨ihf h1, iha h2⟩
  | lam _ _ _ _ iht ihb => intro k ⟨h1, h2⟩; exact ⟨iht h1, ihb h2⟩
  | forallE _ _ _ _ iht ihb => intro k ⟨h1, h2⟩; exact ⟨iht h1, ihb h2⟩
  | letE _ _ _ _ _ iht ihv ihb => intro k ⟨h1, h2, h3⟩; exact ⟨iht h1, ihv h2, ihb h3⟩
  | mdata _ _ ih => intro k h; exact ih h
  | proj _ _ _ ih => intro k h; exact ih h
  | _ => intro _ _; trivial

/-- Well-formed `Δ`: definitions are closed, primitives are closed and literal-respecting. -/
structure GoodΔ (Δ : Name → Option CDecl) : Prop where
  defn : Δ c = some (.defn ps n v) → Closed v
  primClosed : Δ c = some (.prim n run) → ∀ as x, (∀ a ∈ as, Closed a) → run as = some x → Closed x
  primSim : Δ c = some (.prim n run) → ∀ as as' x,
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → (∀ l, a = Expr.lit l → a' = Expr.lit l)) →
    as.length = as'.length → run as = some x → run as' = some x
  alts : Δ c = some (.cases np ni ks) → (k, nf) ∈ ks → Δ k = some d →
    d.valueAt (np + nf) = true → d = .ctor np nf

theorem getElem?_lt {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) : i < xs.length := by
  rcases Nat.lt_or_ge i xs.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h; cases h

theorem idxOf?_mem : ∀ {ks : List (Name × Nat)} {k j nf},
    (ks.map Prod.fst).idxOf? k = some j → (ks.map Prod.snd)[j]? = some nf → (k, nf) ∈ ks
  | [], _, _, _, h1, _ => by simp at h1
  | (k', nf') :: ks, k, j, nf, h1, h2 => by
    by_cases hk : k' = k
    · subst hk
      simp [List.idxOf?_cons] at h1; subst h1
      simp at h2; subst h2; exact .head _
    · have hk' : (k' == k) = false := by simpa using hk
      simp only [List.map_cons, List.idxOf?_cons, hk', Bool.false_eq_true, ↓reduceIte,
        Option.map_eq_some_iff] at h1
      obtain ⟨j', hj', rfl⟩ := h1
      exact .tail _ (idxOf?_mem hj' (by simpa using h2))

theorem deltaClosed (hΔ : GoodΔ Δ) (hc : Δ c = some d) (h : Delta d e x) (he : Closed e) :
    Closed x := by
  cases h with
  | defn => exact Closed.mkAppN (hΔ.defn hc).instantiateLevelParams (Closed.getAppArgs he)
  | prim _ hrun => exact hΔ.primClosed hc _ _ (Closed.getAppArgs he) hrun

theorem iotaClosed (h : Iota d e x) (he : Closed e) : Closed x := by
  have hargs := Closed.getAppArgs he
  cases h with
  | ctor _ hm _ _ _ _ hmin =>
    have hvm := hargs _ (List.mem_of_getElem? hm)
    have hmi := hargs _ (List.mem_of_getElem? hmin)
    exact Closed.mkAppN hmi fun a ha => Closed.getAppArgs hvm a (List.mem_of_mem_drop ha)
  | erased _ _ _ hmin =>
    have hmi := hargs _ (List.mem_of_getElem? hmin)
    exact Closed.mkAppN hmi fun a ha => by rw [List.eq_of_mem_replicate ha]; trivial
  | lit _ _ _ hmin =>
    have hmi := hargs _ (List.mem_of_getElem? hmin)
    split
    · exact hmi
    · exact ⟨hmi, trivial⟩

mutual
theorem evalClosed (hΔ : GoodΔ Δ) : ∀ {e v}, Eval Δ e v → Closed e → Closed v
  | _, _, .erased, _ | _, _, .lit, _ | _, _, .sort, _ => trivial
  | _, _, .forallE, h | _, _, .lam, h => h
  | _, _, .mdata h, hc => evalClosed hΔ h hc
  | _, _, .letE h1 h2, ⟨_, hv, hb⟩ =>
    evalClosed hΔ h2 (hb.instantiateAt (vs := [_]) (by simp [evalClosed hΔ h1 hv]))
  | _, _, .constErased _, _ | _, _, .constValue _ _, _ => trivial
  | _, _, .const hd hc, h => callClosed hΔ hc hd h
  | _, _, .app hf ha, ⟨h1, h2⟩ => applyClosed hΔ ha (evalClosed hΔ hf h1) h2
  | _, _, .projErased _, _ => trivial
  | _, _, .proj hs _ _ hi, h => Closed.getAppArgs (evalClosed hΔ hs h) _ (List.mem_of_getElem? hi)
termination_by structural _ _ h => h

theorem applyClosed (hΔ : GoodΔ Δ) : ∀ {vf a v}, Apply Δ vf a v → Closed vf → Closed a → Closed v
  | _, _, _, .beta ha hb, ⟨_, h2⟩, hca =>
    evalClosed hΔ hb (h2.instantiateAt (vs := [_]) (by simp [evalClosed hΔ ha hca]))
  | _, _, _, .erased _, _, _ => trivial
  | _, _, _, .value _ _ ha _, hcf, hca => ⟨hcf, argClosed hΔ ha hca⟩
  | _, _, _, .const _ hd ha hc, hcf, hca => callClosed hΔ hc hd ⟨hcf, argClosed hΔ ha hca⟩
termination_by structural _ _ _ h => h

theorem argClosed (hΔ : GoodΔ Δ) : ∀ {s a a'}, Arg Δ s a a' → Closed a → Closed a'
  | _, _, _, .strict h, hca => evalClosed hΔ h hca
  | _, _, _, .lazy, hca => hca
termination_by structural _ _ _ h => h

theorem callClosed (hΔ : GoodΔ Δ) : ∀ {d e v c}, Call Δ d e v → Δ c = some d → Closed e → Closed v
  | _, _, _, _, .delta hd he, hc, hce => evalClosed hΔ he (deltaClosed hΔ hc hd hce)
  | _, _, _, _, .iota hi he, _, hce => evalClosed hΔ he (iotaClosed hi hce)
termination_by structural _ _ _ _ h => h
end

def SatCtor (Δ : Name → Option CDecl) (v : Expr) (k : Name) (np nf : Nat) : Prop :=
  ∃ us, v.getAppFn = .const k us ∧ Δ k = some (.ctor np nf) ∧ (Model.getAppArgs v).length = np + nf

def ESim (Δ : Name → Option CDecl) (R : Expr → Expr → Prop) (e e' : Expr) : Prop :=
  ∀ v, Eval Δ e v → ∃ v', Eval Δ e' v' ∧ R v v'

inductive VSimF (Δ : Name → Option CDecl) (R : Expr → Expr → Prop) : Expr → Expr → Prop
  | erased : VSimF Δ R ◾ ◾
  | lit : VSimF Δ R (.lit l) (.lit l)
  | sort : VSimF Δ R (.sort u) (.sort u)
  | forallE : Closed (.forallE n t b bi) → Closed (.forallE n' t' b' bi') →
      VSimF Δ R (.forallE n t b bi) (.forallE n' t' b' bi')
  | ctor : Value Δ v → Closed v → Value Δ v' → Closed v' →
      SatCtor Δ v k np nf → SatCtor Δ v' k np nf →
      All2 R (Model.getAppArgs v) (Model.getAppArgs v') →
      VSimF Δ R v v'
  | fn : Value Δ v → Closed v → Value Δ v' → Closed v' →
      v ≠ ◾ → (∀ l, v ≠ .lit l) → (∀ u, v ≠ .sort u) →
      (∀ n t b bi, v ≠ .forallE n t b bi) →
      (∀ k np nf, ¬ SatCtor Δ v k np nf) →
      (∀ a r, Closed a → Apply Δ v a r → ∃ r', Apply Δ v' a r' ∧ R r r') →
      VSimF Δ R v v'

def VSim (Δ : Name → Option CDecl) (v v' : Expr) : Prop :=
  ∃ R : Expr → Expr → Prop, (∀ x y, R x y → VSimF Δ R x y) ∧ R v v'

theorem VSimF.mono {R S : Expr → Expr → Prop} (hRS : ∀ x y, R x y → S x y)
    {v v'} (h : VSimF Δ R v v') : VSimF Δ S v v' := by
  cases h with
  | erased => exact .erased
  | lit => exact .lit
  | sort => exact .sort
  | forallE h1 h2 => exact .forallE h1 h2
  | ctor hv hcv hv' hcv' hc hc' hargs => exact .ctor hv hcv hv' hcv' hc hc' (hargs.imp hRS)
  | fn hv hcv hv' hcv' h1 h2 h3 h4 h5 happ =>
    exact .fn hv hcv hv' hcv' h1 h2 h3 h4 h5 fun a r hca ha =>
      let ⟨r', ha', hr⟩ := happ a r hca ha; ⟨r', ha', hRS _ _ hr⟩

theorem VSim.unfold {v v'} (h : VSim Δ v v') : VSimF Δ (VSim Δ) v v' := by
  obtain ⟨R, hR, hxy⟩ := h
  exact (hR _ _ hxy).mono fun _ _ h => ⟨R, hR, h⟩

theorem VSim.coind (R : Expr → Expr → Prop) (hR : ∀ x y, R x y → VSimF Δ R x y)
    {v v'} (h : R v v') : VSim Δ v v' := ⟨R, hR, h⟩

theorem VSim.valueL {v v'} (h : VSim Δ v v') : Value Δ v := by
  cases h.unfold <;> first | exact .erased | exact .lit | exact .sort | exact .forallE | assumption

theorem VSim.valueR {v v'} (h : VSim Δ v v') : Value Δ v' := by
  cases h.unfold <;> first | exact .erased | exact .lit | exact .sort | exact .forallE | assumption

theorem VSim.closedL {v v'} (h : VSim Δ v v') : Closed v := by
  cases h.unfold <;> first | exact trivial | assumption

theorem VSim.closedR {v v'} (h : VSim Δ v v') : Closed v' := by
  cases h.unfold <;> first | exact trivial | assumption

theorem VSim.refl (hΔ : GoodΔ Δ) {v} (hv : Value Δ v) (hcv : Closed v) : VSim Δ v v := by
  refine VSim.coind (fun x y => Value Δ x ∧ Closed x ∧ x = y) (fun x y ⟨hx, hcx, hxy⟩ => ?_) ⟨hv, hcv, rfl⟩
  subst hxy
  by_cases h1 : x = ◾
  · subst h1; exact .erased
  by_cases h2 : ∃ l, x = .lit l
  · obtain ⟨l, rfl⟩ := h2; exact .lit
  by_cases h3 : ∃ u, x = .sort u
  · obtain ⟨u, rfl⟩ := h3; exact .sort
  by_cases h4 : ∃ n t b bi, x = .forallE n t b bi
  · obtain ⟨n, t, b, bi, rfl⟩ := h4; exact .forallE hcx hcx
  by_cases h5 : ∃ k np nf, SatCtor Δ x k np nf
  · obtain ⟨k, np, nf, hsc⟩ := h5
    refine .ctor hx hcx hx hcx hsc hsc ?_
    obtain ⟨us, hfn, hdk, _⟩ := hsc
    exact All2.of_get rfl fun i a b ha hb => by
      rw [ha] at hb; cases hb
      exact ⟨Value.arg hx hfn hdk ha rfl, Closed.getAppArgs hcx a (List.mem_of_getElem? ha), rfl⟩
  · exact .fn hx hcx hx hcx h1 (fun l h => h2 ⟨l, h⟩) (fun u h => h3 ⟨u, h⟩)
      (fun n t b bi h => h4 ⟨n, t, b, bi, h⟩) (fun k np nf h => h5 ⟨k, np, nf, h⟩)
      fun a r hca ha => ⟨r, ha, Contextual.Apply.value ha hx, applyClosed hΔ ha hcx hca, rfl⟩

theorem SatCtor.no_apply {v k np nf a r} (hs : SatCtor Δ v k np nf) (ha : Apply Δ v a r) : False := by
  obtain ⟨us, hfn, hdk, hlen⟩ := hs
  cases ha with
  | beta => simp [Expr.getAppFn] at hfn
  | erased => simp at hfn
  | value hfn' hd' _ hv =>
    rw [hfn] at hfn'; cases hfn'; rw [hdk] at hd'; cases hd'
    simp [CDecl.valueAt, hlen] at hv; omega
  | const hfn' hd' _ hc =>
    rw [hfn] at hfn'; cases hfn'; rw [hdk] at hd'; cases hd'
    cases hc with
    | delta h => cases h
    | iota h => cases h

theorem VSim.trans (hΔ : GoodΔ Δ) {v₁ v₂ v₃} (h₁₂ : VSim Δ v₁ v₂) (h₂₃ : VSim Δ v₂ v₃) :
    VSim Δ v₁ v₃ := by
  refine VSim.coind (Δ := Δ) (fun x z => ∃ y, VSim Δ x y ∧ VSim Δ y z) ?_ ⟨v₂, h₁₂, h₂₃⟩
  rintro x z ⟨y, hxy, hyz⟩
  cases hxy.unfold with
  | erased =>
    cases hyz.unfold with
    | erased => exact .erased
    | ctor _ _ _ _ hs => obtain ⟨_, hfn, _⟩ := hs; simp at hfn
    | fn _ _ _ _ h1 => exact absurd rfl h1
  | lit =>
    cases hyz.unfold with
    | lit => exact .lit
    | ctor _ _ _ _ hs => obtain ⟨_, hfn, _⟩ := hs; simp [Expr.getAppFn] at hfn
    | fn _ _ _ _ _ h2 => exact absurd rfl (h2 _)
  | sort =>
    cases hyz.unfold with
    | sort => exact .sort
    | ctor _ _ _ _ hs => obtain ⟨_, hfn, _⟩ := hs; simp [Expr.getAppFn] at hfn
    | fn _ _ _ _ _ _ h3 => exact absurd rfl (h3 _)
  | forallE hcx =>
    cases hyz.unfold with
    | forallE _ hcz => exact .forallE hcx hcz
    | ctor _ _ _ _ hs => obtain ⟨_, hfn, _⟩ := hs; simp [Expr.getAppFn] at hfn
    | fn _ _ _ _ _ _ _ h4 => exact absurd rfl (h4 _ _ _ _)
  | ctor hx hcx hy hcy hsx hsy hargs =>
    cases hyz.unfold with
    | erased => obtain ⟨_, hfn, _⟩ := hsy; simp at hfn
    | lit | sort | forallE => obtain ⟨_, hfn, _⟩ := hsy; simp [Expr.getAppFn] at hfn
    | fn _ _ _ _ _ _ _ _ h5 => exact absurd hsy (h5 _ _ _)
    | ctor _ _ hz hcz hsy' hsz hargs' =>
      obtain ⟨_, hfn1, hd1, _⟩ := hsy
      obtain ⟨_, hfn2, hd2, _⟩ := hsy'
      rw [hfn1] at hfn2; cases hfn2
      rw [hd1] at hd2; cases hd2
      exact .ctor hx hcx hz hcz hsx hsz (hargs.trans (fun _ _ _ h₁ h₂ => ⟨_, h₁, h₂⟩) hargs')
  | fn hx hcx hy hcy h1 h2 h3 h4 h5 happ =>
    refine .fn hx hcx hyz.valueR hyz.closedR h1 h2 h3 h4 h5 fun a r hca ha => ?_
    obtain ⟨r₂, ha₂, hr₁₂⟩ := happ a r hca ha
    cases hyz.unfold with
    | erased =>
      cases ha₂ with
      | erased he => exact ⟨◾, .erased he, ⟨◾, hr₁₂, VSim.refl hΔ .erased trivial⟩⟩
      | value hfn | const hfn => simp at hfn
    | lit | sort | forallE =>
      cases ha₂ with | value hfn | const hfn => simp [Expr.getAppFn] at hfn
    | ctor _ _ _ _ hs => exact absurd ha₂ hs.no_apply
    | fn _ _ _ _ _ _ _ _ _ happ₂ =>
      obtain ⟨r₃, ha₃, hr₂₃⟩ := happ₂ a r₂ hca ha₂
      exact ⟨r₃, ha₃, ⟨r₂, hr₁₂, hr₂₃⟩⟩

def ERef (Δ : Name → Option CDecl) (n : Nat) (e e' : Expr) : Prop :=
  ClosedAt n e ∧ ClosedAt n e' ∧
  ∀ vs, vs.length = n → (∀ u ∈ vs, Value Δ u ∧ Closed u) →
    ESim Δ (VSim Δ) (Model.instantiate e vs) (Model.instantiate e' vs)

theorem ERef.refl (hΔ : GoodΔ Δ) {n e} (hc : ClosedAt n e) : ERef Δ n e e :=
  ⟨hc, hc, fun vs hl hvs v h =>
    ⟨v, h, VSim.refl hΔ (Contextual.Eval.value h)
      (evalClosed hΔ h (ClosedAt.instantiateAt (fun u hu => (hvs u hu).2) (k := 0)
        (by rw [Nat.zero_add, hl]; exact hc)))⟩⟩

theorem ERef.trans (hΔ : GoodΔ Δ) {n e₁ e₂ e₃} (h₁₂ : ERef Δ n e₁ e₂) (h₂₃ : ERef Δ n e₂ e₃) :
    ERef Δ n e₁ e₃ :=
  ⟨h₁₂.1, h₂₃.2.1, fun vs hl hvs v h => by
    obtain ⟨v₂, h₂, hv₁₂⟩ := h₁₂.2.2 vs hl hvs v h
    obtain ⟨v₃, h₃, hv₂₃⟩ := h₂₃.2.2 vs hl hvs v₂ h₂
    exact ⟨v₃, h₃, hv₁₂.trans hΔ hv₂₃⟩⟩

theorem ERef.mono {n m e e'} (hnm : n ≤ m) (h : ERef Δ n e e') : ERef Δ m e e' :=
  ⟨h.1.mono hnm, h.2.1.mono hnm, fun vs hl hvs v he => by
    have h1 : Model.instantiate e vs = Model.instantiate e (vs.take n) := by
      simp only [Model.instantiate]
      conv => lhs; rw [← List.take_append_drop n vs]
      rw [← Model.instantiateAt_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add]
      rw [h.1.instantiateAt_eq]
    have h2 : Model.instantiate e' vs = Model.instantiate e' (vs.take n) := by
      simp only [Model.instantiate]
      conv => lhs; rw [← List.take_append_drop n vs]
      rw [← Model.instantiateAt_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add]
      rw [h.2.1.instantiateAt_eq]
    rw [h1] at he; rw [h2]
    exact h.2.2 (vs.take n) (by simp [hl, hnm]) (fun u hu => hvs u (List.mem_of_mem_take hu)) v he⟩

theorem VSim.eref {n v v'} (h : VSim Δ v v') : ERef Δ n v v' := by
  refine ⟨h.closedL.mono (Nat.zero_le n), h.closedR.mono (Nat.zero_le n), fun vs _ _ r he => ?_⟩
  simp only [Model.instantiate] at he ⊢
  rw [h.closedL.instantiateAt_eq] at he
  rw [h.closedR.instantiateAt_eq]
  cases Eval.det (Contextual.Value.eval h.valueL) he
  exact ⟨v', Contextual.Value.eval h.valueR, h⟩

inductive Howe (Δ : Name → Option CDecl) : Nat → Expr → Expr → Prop
  | bvar : i < n → ERef Δ n (.bvar i) e' → Howe Δ n (.bvar i) e'
  | fvar : ERef Δ n (.fvar x) e' → Howe Δ n (.fvar x) e'
  | mvar : ERef Δ n (.mvar m) e' → Howe Δ n (.mvar m) e'
  | sort : ERef Δ n (.sort u) e' → Howe Δ n (.sort u) e'
  | const : ERef Δ n (.const c us) e' → Howe Δ n (.const c us) e'
  | lit : ERef Δ n (.lit l) e' → Howe Δ n (.lit l) e'
  | forallE : Howe Δ n t t₀ → Howe Δ (n + 1) b b₀ → ERef Δ n (.forallE nm t₀ b₀ bi) e' →
      Howe Δ n (.forallE nm t b bi) e'
  | lam : Howe Δ n t t₀ → Howe Δ (n + 1) b b₀ → ERef Δ n (.lam nm t₀ b₀ bi) e' →
      Howe Δ n (.lam nm t b bi) e'
  | letE : Howe Δ n t t₀ → Howe Δ n v v₀ → Howe Δ (n + 1) b b₀ →
      ERef Δ n (.letE nm t₀ v₀ b₀ nd) e' → Howe Δ n (.letE nm t v b nd) e'
  | app : Howe Δ n f f₀ → Howe Δ n a a₀ → ERef Δ n (.app f₀ a₀) e' → Howe Δ n (.app f a) e'
  | mdata : Howe Δ n e e₀ → ERef Δ n (.mdata m e₀) e' → Howe Δ n (.mdata m e) e'
  | proj : Howe Δ n s s₀ → ERef Δ n (.proj S i s₀) e' → Howe Δ n (.proj S i s) e'

theorem Howe.closedL : ∀ {n e e'}, Howe Δ n e e' → ClosedAt n e
  | _, _, _, .bvar hi _ => hi
  | _, _, _, .fvar _ | _, _, _, .mvar _ | _, _, _, .sort _ | _, _, _, .const _ | _, _, _, .lit _ => trivial
  | _, _, _, .forallE ht hb _ | _, _, _, .lam ht hb _ => ⟨ht.closedL, hb.closedL⟩
  | _, _, _, .letE ht hv hb _ => ⟨ht.closedL, hv.closedL, hb.closedL⟩
  | _, _, _, .app hf ha _ => ⟨hf.closedL, ha.closedL⟩
  | _, _, _, .mdata he _ | _, _, _, .proj he _ => he.closedL

theorem Howe.closedR : ∀ {n e e'}, Howe Δ n e e' → ClosedAt n e'
  | _, _, _, .bvar _ h | _, _, _, .fvar h | _, _, _, .mvar h | _, _, _, .sort h
  | _, _, _, .const h | _, _, _, .lit h | _, _, _, .forallE _ _ h | _, _, _, .lam _ _ h
  | _, _, _, .letE _ _ _ h | _, _, _, .app _ _ h | _, _, _, .mdata _ h | _, _, _, .proj _ h => h.2.1

theorem Howe.rtrans (hΔ : GoodΔ Δ) {n e₁ e₂ e₃} (h₁₂ : Howe Δ n e₁ e₂) (h₂₃ : ERef Δ n e₂ e₃) :
    Howe Δ n e₁ e₃ := by
  cases h₁₂ with
  | bvar hi h => exact .bvar hi (h.trans hΔ h₂₃)
  | fvar h => exact .fvar (h.trans hΔ h₂₃)
  | mvar h => exact .mvar (h.trans hΔ h₂₃)
  | sort h => exact .sort (h.trans hΔ h₂₃)
  | const h => exact .const (h.trans hΔ h₂₃)
  | lit h => exact .lit (h.trans hΔ h₂₃)
  | forallE ht hb h => exact .forallE ht hb (h.trans hΔ h₂₃)
  | lam ht hb h => exact .lam ht hb (h.trans hΔ h₂₃)
  | letE ht hv hb h => exact .letE ht hv hb (h.trans hΔ h₂₃)
  | app hf ha h => exact .app hf ha (h.trans hΔ h₂₃)
  | mdata he h => exact .mdata he (h.trans hΔ h₂₃)
  | proj hs h => exact .proj hs (h.trans hΔ h₂₃)

theorem Howe.refl (hΔ : GoodΔ Δ) : ∀ {n e}, ClosedAt n e → Howe Δ n e e
  | _, .bvar _, hi => .bvar hi (ERef.refl hΔ hi)
  | _, .fvar _, _ => .fvar (ERef.refl hΔ trivial)
  | _, .mvar _, _ => .mvar (ERef.refl hΔ trivial)
  | _, .sort _, _ => .sort (ERef.refl hΔ trivial)
  | _, .const _ _, _ => .const (ERef.refl hΔ trivial)
  | _, .lit _, _ => .lit (ERef.refl hΔ trivial)
  | _, .forallE _ _ _ _, ⟨ht, hb⟩ => .forallE (Howe.refl hΔ ht) (Howe.refl hΔ hb) (ERef.refl hΔ ⟨ht, hb⟩)
  | _, .lam _ _ _ _, ⟨ht, hb⟩ => .lam (Howe.refl hΔ ht) (Howe.refl hΔ hb) (ERef.refl hΔ ⟨ht, hb⟩)
  | _, .letE _ _ _ _ _, ⟨ht, hv, hb⟩ =>
    .letE (Howe.refl hΔ ht) (Howe.refl hΔ hv) (Howe.refl hΔ hb) (ERef.refl hΔ ⟨ht, hv, hb⟩)
  | _, .app _ _, ⟨hf, ha⟩ => .app (Howe.refl hΔ hf) (Howe.refl hΔ ha) (ERef.refl hΔ ⟨hf, ha⟩)
  | _, .mdata _ _, he => .mdata (Howe.refl hΔ he) (ERef.refl hΔ he)
  | _, .proj _ _ _, hs => .proj (Howe.refl hΔ hs) (ERef.refl hΔ hs)

theorem Howe.of_eref (hΔ : GoodΔ Δ) {n e e'} (h : ERef Δ n e e') : Howe Δ n e e' :=
  (Howe.refl hΔ h.1).rtrans hΔ h

theorem Howe.mono {n m e e'} (hnm : n ≤ m) (h : Howe Δ n e e') : Howe Δ m e e' := by
  induction h generalizing m with
  | bvar hi h => exact .bvar (Nat.lt_of_lt_of_le hi hnm) (h.mono hnm)
  | fvar h => exact .fvar (h.mono hnm)
  | mvar h => exact .mvar (h.mono hnm)
  | sort h => exact .sort (h.mono hnm)
  | const h => exact .const (h.mono hnm)
  | lit h => exact .lit (h.mono hnm)
  | forallE _ _ h iht ihb => exact .forallE (iht hnm) (ihb (Nat.add_le_add_right hnm 1)) (h.mono hnm)
  | lam _ _ h iht ihb => exact .lam (iht hnm) (ihb (Nat.add_le_add_right hnm 1)) (h.mono hnm)
  | letE _ _ _ h iht ihv ihb =>
    exact .letE (iht hnm) (ihv hnm) (ihb (Nat.add_le_add_right hnm 1)) (h.mono hnm)
  | app _ _ h ihf iha => exact .app (ihf hnm) (iha hnm) (h.mono hnm)
  | mdata _ h ih => exact .mdata (ih hnm) (h.mono hnm)
  | proj _ h ih => exact .proj (ih hnm) (h.mono hnm)

theorem ERef.subst1 {k e e' v} (h : ERef Δ (k + 1) e e') (hv : Value Δ v) (hcv : Closed v) :
    ERef Δ k (Model.instantiateAt [v] k e) (Model.instantiateAt [v] k e') := by
  refine ⟨h.1.instantiateAt (by simp [hcv]), h.2.1.instantiateAt (by simp [hcv]), fun vs hl hvs r he => ?_⟩
  simp only [Model.instantiate] at he ⊢
  rw [show k = 0 + vs.length by omega] at he ⊢
  rw [Model.instantiateAt_append] at he ⊢
  exact h.2.2 (vs ++ [v]) (by simp [hl]) (fun u hu => by
    simp at hu; rcases hu with hu | rfl; exact hvs u hu; exact ⟨hv, hcv⟩) r he

theorem Howe.subst1 (hΔ : GoodΔ Δ) {v v'} (hv' : Value Δ v') (hvv' : Howe Δ 0 v v') :
    ∀ {k e e'}, Howe Δ (k + 1) e e' →
      Howe Δ k (Model.instantiateAt [v] k e) (Model.instantiateAt [v'] k e') := by
  intro k e e' h
  generalize hn : k + 1 = n at h
  induction h generalizing k with
  | bvar hi hr =>
    subst hn
    rename_i i _
    have hstep := hr.subst1 hv' hvv'.closedR
    simp only [Model.instantiateAt] at hstep ⊢
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte] at hstep ⊢
      exact .bvar hlt hstep
    · simp only [hlt, ↓reduceIte] at hstep ⊢
      have heq : i - k = 0 := by omega
      simp only [heq, List.getElem?_cons_zero, hvv'.closedL.liftLooseBVars_eq,
        hvv'.closedR.liftLooseBVars_eq] at hstep ⊢
      exact (hvv'.mono (Nat.zero_le k)).rtrans hΔ hstep
  | fvar hr => subst hn; exact .fvar (hr.subst1 hv' hvv'.closedR)
  | mvar hr => subst hn; exact .mvar (hr.subst1 hv' hvv'.closedR)
  | sort hr => subst hn; exact .sort (hr.subst1 hv' hvv'.closedR)
  | const hr => subst hn; exact .const (hr.subst1 hv' hvv'.closedR)
  | lit hr => subst hn; exact .lit (hr.subst1 hv' hvv'.closedR)
  | forallE _ _ hr iht ihb =>
    subst hn; exact .forallE (iht rfl) (ihb rfl) (hr.subst1 hv' hvv'.closedR)
  | lam _ _ hr iht ihb =>
    subst hn; exact .lam (iht rfl) (ihb rfl) (hr.subst1 hv' hvv'.closedR)
  | letE _ _ _ hr iht ihv ihb =>
    subst hn; exact .letE (iht rfl) (ihv rfl) (ihb rfl) (hr.subst1 hv' hvv'.closedR)
  | app _ _ hr ihf iha =>
    subst hn; exact .app (ihf rfl) (iha rfl) (hr.subst1 hv' hvv'.closedR)
  | mdata _ hr ih => subst hn; exact .mdata (ih rfl) (hr.subst1 hv' hvv'.closedR)
  | proj _ hr ih => subst hn; exact .proj (ih rfl) (hr.subst1 hv' hvv'.closedR)

/-! ## Key Lemma & Congruence -/

theorem Eval.mkAppN_head {f vf : Expr} (hf : Eval Δ f vf) {as : List Expr} :
    ∀ {r}, Eval Δ (Model.mkAppN vf as) r → Eval Δ (Model.mkAppN f as) r := by
  induction as using OpSem.LCNF.list_snoc_induction with
  | nil =>
    intro r h
    cases Eval.det (Contextual.Value.eval (Contextual.Eval.value hf)) h
    exact hf
  | snoc as a ih =>
    intro r h
    rw [Model.mkAppN_snoc] at h ⊢
    cases h with
    | app h1 h2 => exact .app (ih h1) h2

/-- Replacing a lazy argument `va` by `a` (where `Eval Δ a va`) preserves `VSim`. -/
theorem VSim.lazy_arg (hΔ : GoodΔ Δ) {a va : Expr} (ha : Eval Δ a va) (hca : Closed a) :
    ∀ {c us d pre suf}, Δ c = some d → d.strictAt pre.length = false →
      Value Δ (Model.mkAppN (.const c us) (pre ++ va :: suf)) →
      Closed (Model.mkAppN (.const c us) (pre ++ va :: suf)) →
      Value Δ (Model.mkAppN (.const c us) (pre ++ a :: suf)) →
      Closed (Model.mkAppN (.const c us) (pre ++ a :: suf)) →
      VSim Δ (Model.mkAppN (.const c us) (pre ++ va :: suf))
        (Model.mkAppN (.const c us) (pre ++ a :: suf)) := by
  intro c us d pre suf hd hns hv1 hc1 hv2 hc2
  let R : Expr → Expr → Prop := fun x y =>
    VSim Δ x y ∨
    ∃ c us d pre suf, Δ c = some d ∧ d.strictAt pre.length = false ∧
      x = Model.mkAppN (.const c us) (pre ++ va :: suf) ∧
      y = Model.mkAppN (.const c us) (pre ++ a :: suf) ∧
      Value Δ x ∧ Closed x ∧ Value Δ y ∧ Closed y
  refine VSim.coind R ?_ (.inr ⟨c, us, d, pre, suf, hd, hns, rfl, rfl, hv1, hc1, hv2, hc2⟩)
  rintro x y (hsim | ⟨c, us, d, pre, suf, hd, hns, rfl, rfl, hv1, hc1, hv2, hc2⟩)
  · exact hsim.unfold.mono fun _ _ h => .inl h
  · have hfn1 : (Model.mkAppN (.const c us) (pre ++ va :: suf)).getAppFn = .const c us :=
      Model.getAppFn_mkAppN
    have hfn2 : (Model.mkAppN (.const c us) (pre ++ a :: suf)).getAppFn = .const c us :=
      Model.getAppFn_mkAppN
    have hargs1 : Model.getAppArgs (Model.mkAppN (.const c us) (pre ++ va :: suf)) = pre ++ va :: suf := by
      simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
    have hargs2 : Model.getAppArgs (Model.mkAppN (.const c us) (pre ++ a :: suf)) = pre ++ a :: suf := by
      simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
    have hne_ctor : ∀ np nf, d ≠ .ctor np nf := by rintro np nf rfl; simp [CDecl.strictAt] at hns
    have hne_defn : ∀ ps n v, d ≠ .defn ps n v := by rintro ps n v rfl; simp [CDecl.strictAt] at hns
    have hne_prim : ∀ n run, d ≠ .prim n run := by rintro n run rfl; simp [CDecl.strictAt] at hns
    have hne_erased : d ≠ .erased := by rintro rfl; simp [CDecl.strictAt] at hns
    refine .fn hv1 hc1 hv2 hc2
      (fun h => by rw [h] at hfn1; simp at hfn1)
      (fun l h => by rw [h] at hfn1; simp [Expr.getAppFn] at hfn1)
      (fun u h => by rw [h] at hfn1; simp [Expr.getAppFn] at hfn1)
      (fun n t b bi h => by rw [h] at hfn1; simp [Expr.getAppFn] at hfn1)
      (fun k np nf ⟨_, hfn', hdk, _⟩ => by
        rw [hfn1] at hfn'; cases hfn'; rw [hd] at hdk; cases hdk; exact hne_ctor np nf rfl)
      fun b r hcb happ => ?_
    generalize hx : Model.mkAppN (.const c us) (pre ++ va :: suf) = x at happ
    cases happ with
    | beta => rw [hx] at hfn1; simp [Expr.getAppFn] at hfn1
    | erased => rw [hx] at hfn1; simp at hfn1
    | value hfn' hd' harg hval =>
      rename_i _ _ a' _
      subst hx
      rw [hfn1] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      have hlen : (Model.getAppArgs (Model.mkAppN (.const c us) (pre ++ va :: suf))).length =
          (Model.getAppArgs (Model.mkAppN (.const c us) (pre ++ a :: suf))).length := by
        simp [hargs1, hargs2]
      have happ2 : Apply Δ (Model.mkAppN (.const c us) (pre ++ a :: suf)) b
          (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) a') :=
        .value hfn2 hd (hlen ▸ harg) (hlen ▸ hval)
      refine ⟨_, happ2, .inr ⟨c, us, d, pre, suf ++ [a'], hd, hns, ?_, ?_,
        Contextual.Apply.value (.value hfn1 hd harg hval) hv1,
        applyClosed hΔ (.value hfn1 hd harg hval) hc1 hcb,
        Contextual.Apply.value happ2 hv2, applyClosed hΔ happ2 hc2 hcb⟩⟩
      · rw [← Model.mkAppN_snoc]; simp
      · rw [← Model.mkAppN_snoc]; simp
    | const hfn' hd' harg hcall =>
      subst hx
      rw [hfn1] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      have hlen : (Model.getAppArgs (Model.mkAppN (.const c us) (pre ++ va :: suf))).length =
          (Model.getAppArgs (Model.mkAppN (.const c us) (pre ++ a :: suf))).length := by
        simp [hargs1, hargs2]
      cases hcall with
      | delta hdel _ =>
        cases hdel with
        | defn => exact absurd rfl (hne_defn _ _ _)
        | prim => exact absurd rfl (hne_prim _ _)
      | iota hiota heval =>
        rename_i b' x
        have heq_pos : ∀ {i} {u}, i ≠ pre.length →
            (pre ++ va :: (suf ++ [b']))[i]? = some u → (pre ++ a :: (suf ++ [b']))[i]? = some u := by
          intro i u hne hget
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rw [List.getElem?_append_left hlt] at hget ⊢; exact hget
          · rw [List.getElem?_append_right (by omega)] at hget ⊢
            cases hk : i - pre.length with
            | zero => omega
            | succ k => rw [hk] at hget; exact hget
        have hmin_case : ∀ {i : Nat} {m}, (pre ++ va :: (suf ++ [b']))[i]? = some m →
            ((pre ++ a :: (suf ++ [b']))[i]? = some m) ∨ (m = va ∧ (pre ++ a :: (suf ++ [b']))[i]? = some a) := by
          intro i m hget
          by_cases heq : i = pre.length
          · subst heq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget ⊢
            cases hget; exact .inr ⟨rfl, rfl⟩
          · exact .inl (heq_pos heq hget)
        have hargs1' : Model.getAppArgs (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') =
            pre ++ va :: (suf ++ [b']) := by
          simp [Model.getAppArgs, hargs1]
        have hargs2' : Model.getAppArgs (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') =
            pre ++ a :: (suf ++ [b']) := by
          simp [Model.getAppArgs, hargs2]
        have hne_maj : ∀ np ni ks, d = .cases np ni ks → np + 1 + ni ≠ pre.length := by
          rintro np ni ks rfl heq; simp [CDecl.strictAt, heq] at hns
        cases hiota with
        | ctor h1 h2 h3 h4 h5 h6 h7 =>
          rw [hargs1'] at h1 h2 h7
          have h2' := heq_pos (hne_maj _ _ _ rfl) h2
          have hi1 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') _ :=
            .ctor (by rw [hargs1']; exact h1) (by rw [hargs1']; exact h2) h3 h4 h5 h6 (by rw [hargs1']; exact h7)
          have hcl_app : Closed (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') :=
            ⟨hc1, argClosed hΔ harg hcb⟩
          rcases hmin_case h7 with h7' | ⟨rfl, h7'⟩
          · have hi2 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') _ :=
              .ctor (by rw [hargs2']; simpa using h1) (by rw [hargs2']; exact h2') h3 h4 h5 h6
                (by rw [hargs2']; exact h7')
            exact ⟨r, .const hfn2 hd (hlen ▸ harg) (.iota hi2 heval),
              .inl (VSim.refl hΔ (Contextual.Eval.value heval) (evalClosed hΔ heval (iotaClosed hi1 hcl_app)))⟩
          · have hi2 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') _ :=
              .ctor (by rw [hargs2']; simpa using h1) (by rw [hargs2']; exact h2') h3 h4 h5 h6
                (by rw [hargs2']; exact h7')
            exact ⟨r, .const hfn2 hd (hlen ▸ harg) (.iota hi2 (Eval.mkAppN_head ha heval)),
              .inl (VSim.refl hΔ (Contextual.Eval.value heval) (evalClosed hΔ heval (iotaClosed hi1 hcl_app)))⟩
        | erased h1 h2 h3 h4 =>
          rw [hargs1'] at h1 h2 h4
          have h2' := heq_pos (hne_maj _ _ _ rfl) h2
          have hi1 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') _ :=
            .erased (by rw [hargs1']; exact h1) (by rw [hargs1']; exact h2) h3 (by rw [hargs1']; exact h4)
          have hcl_app : Closed (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') :=
            ⟨hc1, argClosed hΔ harg hcb⟩
          rcases hmin_case h4 with h4' | ⟨rfl, h4'⟩
          · have hi2 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') _ :=
              .erased (by rw [hargs2']; simpa using h1) (by rw [hargs2']; exact h2') h3 (by rw [hargs2']; exact h4')
            exact ⟨r, .const hfn2 hd (hlen ▸ harg) (.iota hi2 heval),
              .inl (VSim.refl hΔ (Contextual.Eval.value heval) (evalClosed hΔ heval (iotaClosed hi1 hcl_app)))⟩
          · have hi2 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') _ :=
              .erased (by rw [hargs2']; simpa using h1) (by rw [hargs2']; exact h2') h3 (by rw [hargs2']; exact h4')
            exact ⟨r, .const hfn2 hd (hlen ▸ harg) (.iota hi2 (Eval.mkAppN_head ha heval)),
              .inl (VSim.refl hΔ (Contextual.Eval.value heval) (evalClosed hΔ heval (iotaClosed hi1 hcl_app)))⟩
        | lit h1 h2 h3 h4 =>
          rename_i _ _ m _ _
          rw [hargs1'] at h1 h2 h4
          have h2' := heq_pos (hne_maj _ _ _ rfl) h2
          have hi1 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') _ :=
            .lit (by rw [hargs1']; exact h1) (by rw [hargs1']; exact h2) h3 (by rw [hargs1']; exact h4)
          have hcl_app : Closed (.app (Model.mkAppN (.const c us) (pre ++ va :: suf)) b') :=
            ⟨hc1, argClosed hΔ harg hcb⟩
          rcases hmin_case h4 with h4' | ⟨rfl, h4'⟩
          · have hi2 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') _ :=
              .lit (by rw [hargs2']; simpa using h1) (by rw [hargs2']; exact h2') h3 (by rw [hargs2']; exact h4')
            exact ⟨r, .const hfn2 hd (hlen ▸ harg) (.iota hi2 heval),
              .inl (VSim.refl hΔ (Contextual.Eval.value heval) (evalClosed hΔ heval (iotaClosed hi1 hcl_app)))⟩
          · have hi2 : Iota (.cases _ _ _) (.app (Model.mkAppN (.const c us) (pre ++ a :: suf)) b') _ :=
              .lit (by rw [hargs2']; simpa using h1) (by rw [hargs2']; exact h2') h3 (by rw [hargs2']; exact h4')
            have he2 : Eval Δ (if m = 0 then a else .app a (.lit (.natVal (m - 1)))) r := by
              by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte] at heval ⊢
              · exact Eval.mkAppN_head (as := []) ha heval
              · exact Eval.mkAppN_head (as := [_]) ha heval
            exact ⟨r, .const hfn2 hd (hlen ▸ harg) (.iota hi2 he2),
              .inl (VSim.refl hΔ (Contextual.Eval.value heval) (evalClosed hΔ heval (iotaClosed hi1 hcl_app)))⟩

theorem Apply.eval_arg (hΔ : GoodΔ Δ) {vf a va r : Expr} (hvf : Value Δ vf) (hcf : Closed vf)
    (hca : Closed a) (ha : Eval Δ a va) (happ : Apply Δ vf va r) :
    ∃ r', Apply Δ vf a r' ∧ VSim Δ r r' := by
  have hcr := applyClosed hΔ happ hcf (evalClosed hΔ ha hca)
  have hvr := Contextual.Apply.value happ hvf
  cases happ with
  | beta h1 h2 =>
    cases Eval.det (Contextual.Value.eval (Contextual.Eval.value ha)) h1
    exact ⟨r, .beta ha h2, VSim.refl hΔ hvr hcr⟩
  | erased _ => exact ⟨◾, .erased ha, VSim.refl hΔ .erased trivial⟩
  | value hfn hd harg hval =>
    rename_i c d _ us
    generalize hs : d.strictAt (Model.getAppArgs vf).length = s at harg
    cases harg with
    | strict h1 =>
      cases Eval.det (Contextual.Value.eval (Contextual.Eval.value ha)) h1
      exact ⟨_, .value hfn hd (hs ▸ .strict ha) hval, VSim.refl hΔ hvr hcr⟩
    | lazy =>
      have hmk := Model.mkAppN_getAppArgs hfn
      have happ2 : Apply Δ vf a (.app vf a) := .value hfn hd (hs ▸ .lazy) hval
      refine ⟨.app vf a, happ2, ?_⟩
      have hsim := VSim.lazy_arg hΔ ha hca (us := us) (pre := Model.getAppArgs vf) (suf := []) hd hs
        (by simpa [Model.mkAppN_snoc, hmk] using hvr) (by simpa [Model.mkAppN_snoc, hmk] using hcr)
        (by simpa [Model.mkAppN_snoc, hmk] using Contextual.Apply.value happ2 hvf)
        (by simpa [Model.mkAppN_snoc, hmk] using applyClosed hΔ happ2 hcf hca)
      simpa [Model.mkAppN_snoc, hmk] using hsim
  | const hfn hd harg hcall =>
    rename_i c d _ us
    generalize hs : d.strictAt (Model.getAppArgs vf).length = s at harg
    cases harg with
    | strict h1 =>
      cases Eval.det (Contextual.Value.eval (Contextual.Eval.value ha)) h1
      exact ⟨r, .const hfn hd (hs ▸ .strict ha) hcall, VSim.refl hΔ hvr hcr⟩
    | lazy =>
      cases hcall with
      | delta hdel _ =>
        cases hdel <;> simp [CDecl.strictAt] at hs
      | iota hiota heval =>
        have hne_maj : ∀ np ni ks, d = .cases np ni ks → np + 1 + ni ≠ (Model.getAppArgs vf).length := by
          rintro np ni ks rfl heq; simp [CDecl.strictAt, heq] at hs
        have hargs1 : Model.getAppArgs (.app vf va) = Model.getAppArgs vf ++ [va] := rfl
        have hargs2 : Model.getAppArgs (.app vf a) = Model.getAppArgs vf ++ [a] := rfl
        have hpos : ∀ {i : Nat} {u}, i ≠ (Model.getAppArgs vf).length →
            (Model.getAppArgs vf ++ [va])[i]? = some u → (Model.getAppArgs vf ++ [a])[i]? = some u := by
          intro i u hne hg
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rw [List.getElem?_append_left hlt] at hg ⊢; exact hg
          · rw [List.getElem?_append_right (by omega)] at hg ⊢
            cases hk : i - (Model.getAppArgs vf).length with
            | zero => omega
            | succ k => rw [hk] at hg; simp at hg
        have hmcase : ∀ {i : Nat} {m}, (Model.getAppArgs vf ++ [va])[i]? = some m →
            ((Model.getAppArgs vf ++ [a])[i]? = some m) ∨ (m = va ∧ (Model.getAppArgs vf ++ [a])[i]? = some a) := by
          intro i m hg
          by_cases heq : i = (Model.getAppArgs vf).length
          · subst heq; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hg ⊢
            cases hg; exact .inr ⟨rfl, rfl⟩
          · exact .inl (hpos heq hg)
        have hlazy : Arg Δ (d.strictAt (Model.getAppArgs vf).length) a a := hs ▸ Arg.lazy
        cases hiota with
        | ctor h1 h2 h3 h4 h5 h6 h7 =>
          rw [hargs1] at h1 h2 h7
          have h2' := hpos (hne_maj _ _ _ rfl) h2
          rcases hmcase h7 with h7' | ⟨rfl, h7'⟩
          · exact ⟨r, .const hfn hd hlazy (.iota (.ctor (by rw [hargs2]; simpa using h1)
              (by rw [hargs2]; exact h2') h3 h4 h5 h6 (by rw [hargs2]; exact h7')) heval),
              VSim.refl hΔ hvr hcr⟩
          · exact ⟨r, .const hfn hd hlazy (.iota (.ctor (by rw [hargs2]; simpa using h1)
              (by rw [hargs2]; exact h2') h3 h4 h5 h6 (by rw [hargs2]; exact h7'))
              (Eval.mkAppN_head ha heval)), VSim.refl hΔ hvr hcr⟩
        | erased h1 h2 h3 h4 =>
          rw [hargs1] at h1 h2 h4
          have h2' := hpos (hne_maj _ _ _ rfl) h2
          rcases hmcase h4 with h4' | ⟨rfl, h4'⟩
          · exact ⟨r, .const hfn hd hlazy (.iota (.erased (by rw [hargs2]; simpa using h1)
              (by rw [hargs2]; exact h2') h3 (by rw [hargs2]; exact h4')) heval), VSim.refl hΔ hvr hcr⟩
          · exact ⟨r, .const hfn hd hlazy (.iota (.erased (by rw [hargs2]; simpa using h1)
              (by rw [hargs2]; exact h2') h3 (by rw [hargs2]; exact h4'))
              (Eval.mkAppN_head ha heval)), VSim.refl hΔ hvr hcr⟩
        | lit h1 h2 h3 h4 =>
          rename_i _ _ m _ _
          rw [hargs1] at h1 h2 h4
          have h2' := hpos (hne_maj _ _ _ rfl) h2
          rcases hmcase h4 with h4' | ⟨rfl, h4'⟩
          · exact ⟨r, .const hfn hd hlazy (.iota (.lit (by rw [hargs2]; simpa using h1)
              (by rw [hargs2]; exact h2') h3 (by rw [hargs2]; exact h4')) heval), VSim.refl hΔ hvr hcr⟩
          · have he2 : Eval Δ (if m = 0 then a else .app a (.lit (.natVal (m - 1)))) r := by
              by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte] at heval ⊢
              · exact Eval.mkAppN_head (as := []) ha heval
              · exact Eval.mkAppN_head (as := [_]) ha heval
            exact ⟨r, .const hfn hd hlazy (.iota (.lit (by rw [hargs2]; simpa using h1)
              (by rw [hargs2]; exact h2') h3 (by rw [hargs2]; exact h4')) he2), VSim.refl hΔ hvr hcr⟩

/-- Value-level Howe relation produced by the Key Lemma. -/
inductive HoweV (Δ : Name → Option CDecl) : Expr → Expr → Prop
  | erased : VSim Δ ◾ v' → HoweV Δ ◾ v'
  | lit : VSim Δ (.lit l) v' → HoweV Δ (.lit l) v'
  | sort : VSim Δ (.sort u) v' → HoweV Δ (.sort u) v'
  | forallE : Howe Δ 0 t t₀ → Howe Δ 1 b b₀ → VSim Δ (.forallE n t₀ b₀ bi) v' →
      HoweV Δ (.forallE n t b bi) v'
  | lam : Howe Δ 0 t t₀ → Howe Δ 1 b b₀ → VSim Δ (.lam n t₀ b₀ bi) v' →
      HoweV Δ (.lam n t b bi) v'
  | constApp : Value Δ v → Closed v → v.getAppFn = .const c us → Δ c = some d →
      (args₀ : List Expr) → args₀.length = (Model.getAppArgs v).length →
      (∀ (i : Nat) a a₀, (Model.getAppArgs v)[i]? = some a → args₀[i]? = some a₀ →
        d.strictAt i = true → HoweV Δ a a₀) →
      (∀ (i : Nat) a a₀, (Model.getAppArgs v)[i]? = some a → args₀[i]? = some a₀ →
        d.strictAt i = false → Howe Δ 0 a a₀) →
      VSim Δ (Model.mkAppN (.const c us) args₀) v' →
      HoweV Δ v v'

theorem HoweV.rtrans (hΔ : GoodΔ Δ) {v v₁ v₂} (h₁ : HoweV Δ v v₁) (h₂ : VSim Δ v₁ v₂) :
    HoweV Δ v v₂ := by
  cases h₁ with
  | erased h => exact .erased (h.trans hΔ h₂)
  | lit h => exact .lit (h.trans hΔ h₂)
  | sort h => exact .sort (h.trans hΔ h₂)
  | forallE ht hb h => exact .forallE ht hb (h.trans hΔ h₂)
  | lam ht hb h => exact .lam ht hb (h.trans hΔ h₂)
  | constApp hv hcv hfn hd args₀ hl hs hlz h =>
    exact .constApp hv hcv hfn hd args₀ hl hs hlz (h.trans hΔ h₂)

theorem HoweV.valueL : ∀ {v v'}, HoweV Δ v v' → Value Δ v
  | _, _, .erased _ => .erased
  | _, _, .lit _ => .lit
  | _, _, .sort _ => .sort
  | _, _, .forallE .. => .forallE
  | _, _, .lam .. => .lam
  | _, _, .constApp hv .. => hv

theorem HoweV.valueR : ∀ {v v'}, HoweV Δ v v' → Value Δ v'
  | _, _, .erased h | _, _, .lit h | _, _, .sort h
  | _, _, .forallE _ _ h | _, _, .lam _ _ h | _, _, .constApp _ _ _ _ _ _ _ _ h => h.valueR

theorem HoweV.closedL : ∀ {v v'}, HoweV Δ v v' → Closed v
  | _, _, .erased _ | _, _, .lit _ | _, _, .sort _ => trivial
  | _, _, .forallE ht hb _ | _, _, .lam ht hb _ => ⟨ht.closedL, hb.closedL⟩
  | _, _, .constApp _ hcv .. => hcv

theorem HoweV.closedR : ∀ {v v'}, HoweV Δ v v' → Closed v'
  | _, _, .erased h | _, _, .lit h | _, _, .sort h
  | _, _, .forallE _ _ h | _, _, .lam _ _ h | _, _, .constApp _ _ _ _ _ _ _ _ h => h.closedR

theorem Howe.mkAppN (hΔ : GoodΔ Δ) {n f f₀ as as₀} (hf : Howe Δ n f f₀)
    (has : All2 (Howe Δ n) as as₀) : Howe Δ n (Model.mkAppN f as) (Model.mkAppN f₀ as₀) := by
  induction has generalizing f f₀ with
  | nil => exact hf
  | cons ha _ ih =>
    exact ih (.app hf ha (ERef.refl hΔ ⟨hf.closedR, ha.closedR⟩))

theorem HoweV.toHowe (hΔ : GoodΔ Δ) : ∀ {v v'}, HoweV Δ v v' → Howe Δ 0 v v'
  | _, _, .erased h => .mvar h.eref
  | _, _, .lit h => .lit h.eref
  | _, _, .sort h => .sort h.eref
  | _, _, .forallE ht hb h => .forallE ht hb h.eref
  | _, _, .lam ht hb h => .lam ht hb h.eref
  | v, v', .constApp (d := d) _ _ hfn hd args₀ hl hs hlz hsim => by
    have hall : All2 (Howe Δ 0) (Model.getAppArgs v) args₀ :=
      All2.of_get hl.symm fun i a a₀ ha ha₀ => by
        cases hst : d.strictAt i
        · exact hlz i a a₀ ha ha₀ hst
        · exact (hs i a a₀ ha ha₀ hst).toHowe hΔ
    rw [← Model.mkAppN_getAppArgs hfn]
    exact (Howe.mkAppN hΔ (.const (ERef.refl hΔ trivial)) hall).rtrans hΔ hsim.eref

theorem sizeOf_mem_getAppArgs {e a : Expr} (hm : a ∈ Model.getAppArgs e) : sizeOf a < sizeOf e := by
  induction e with
  | app f x ihf _ =>
    simp [Model.getAppArgs] at hm
    rcases hm with hm | rfl
    · have := ihf hm; simp +arith [sizeOf, Expr._sizeOf_1] at *; omega
    · simp +arith [sizeOf, Expr._sizeOf_1] at *
  | _ => simp [Model.getAppArgs] at hm

theorem HoweV.of_vsim_aux (hΔ : GoodΔ Δ) : ∀ {v v'}, Value Δ v → VSim Δ v v' → HoweV Δ v v'
  | _, _, .erased, h => .erased h
  | _, _, .lit, h => .lit h
  | _, _, .sort, h => .sort h
  | _, _, .forallE, h => .forallE (Howe.refl hΔ h.closedL.1) (Howe.refl hΔ h.closedL.2) h
  | _, _, .lam, h => .lam (Howe.refl hΔ h.closedL.1) (Howe.refl hΔ h.closedL.2) h
  | _, _, .const hd hval, h =>
    .constApp (.const hd hval) h.closedL rfl hd [] rfl (by simp [Model.getAppArgs]) (by simp [Model.getAppArgs]) h
  | .app f a, _, .app hf hfn hd hval ha, h =>
    let hv' : Value Δ (.app f a) := .app hf hfn hd hval ha
    let hcv := h.closedL
    let hfn' : (Expr.app f a).getAppFn = .const _ _ := hfn
    let hmk := Model.mkAppN_getAppArgs hfn'
    .constApp hv' hcv hfn' hd (Model.getAppArgs (.app f a)) rfl
      (fun i x b h1 h2 hs => by
        rw [h1] at h2; cases h2
        exact HoweV.of_vsim_aux hΔ (Value.arg hv' hfn' hd h1 hs)
          (VSim.refl hΔ (Value.arg hv' hfn' hd h1 hs)
            (Closed.getAppArgs hcv x (List.mem_of_getElem? h1))))
      (fun i x b h1 h2 _ => by
        rw [h1] at h2; cases h2
        exact Howe.refl hΔ (Closed.getAppArgs hcv x (List.mem_of_getElem? h1)))
      (by rwa [hmk])
termination_by v _ _ _ => sizeOf v
decreasing_by
  exact sizeOf_mem_getAppArgs (List.mem_of_getElem? h1)

theorem HoweV.of_vsim (hΔ : GoodΔ Δ) {v v'} (h : VSim Δ v v') : HoweV Δ v v' :=
  HoweV.of_vsim_aux hΔ h.valueL h

theorem HoweV.erased_inv {v'} (h : HoweV Δ ◾ v') : v' = ◾ := by
  cases h with
  | erased hs =>
    cases hs.unfold with
    | erased => rfl
    | ctor _ _ _ _ hsc => obtain ⟨_, hfn, _⟩ := hsc; simp at hfn
    | fn _ _ _ _ h1 => exact absurd rfl h1
  | constApp _ _ hfn => simp at hfn

theorem HoweV.lit_inv {l v'} (h : HoweV Δ (.lit l) v') : v' = Expr.lit l := by
  cases h with
  | lit hs =>
    cases hs.unfold with
    | lit => rfl
    | ctor _ _ _ _ hsc => obtain ⟨_, hfn, _⟩ := hsc; simp [Expr.getAppFn] at hfn
    | fn _ _ _ _ _ h2 => exact absurd rfl (h2 _)
  | constApp _ _ hfn => simp [Expr.getAppFn] at hfn

theorem HoweV.ctor_inv (hΔ : GoodΔ Δ) {v v' k us np nf} (h : HoweV Δ v v')
    (hfn : v.getAppFn = .const k us) (hd : Δ k = some (.ctor np nf))
    (hlen : (Model.getAppArgs v).length = np + nf) :
    ∃ us', v'.getAppFn = .const k us' ∧
      All2 (HoweV Δ) (Model.getAppArgs v) (Model.getAppArgs v') := by
  cases h with
  | erased => simp at hfn
  | lit | sort | forallE | lam => simp [Expr.getAppFn] at hfn
  | constApp _ _ hfn' hd' args₀ hl hs _ hsim =>
    rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
    have hsc0 : SatCtor Δ (Model.mkAppN (.const k us) args₀) k np nf :=
      ⟨us, Model.getAppFn_mkAppN, hd, by simp [Model.getAppArgs_mkAppN, Model.getAppArgs, hl, hlen]⟩
    have hun := hsim.unfold
    generalize hm0 : Model.mkAppN (.const k us) args₀ = m0 at hun hsc0
    cases hun with
    | erased => obtain ⟨_, h1, _⟩ := hsc0; simp at h1
    | lit | sort | forallE => obtain ⟨_, h1, _⟩ := hsc0; simp [Expr.getAppFn] at h1
    | fn _ _ _ _ _ _ _ _ h5 => exact absurd hsc0 (h5 _ _ _)
    | ctor _ _ _ _ hsc0' hsc' hall =>
      subst hm0
      obtain ⟨_, hfn1, hd1, _⟩ := hsc0
      obtain ⟨_, hfn2, hd2, _⟩ := hsc0'
      rw [hfn1] at hfn2; cases hfn2; rw [hd1] at hd2; cases hd2
      obtain ⟨us', hfn', _, _⟩ := hsc'
      simp only [Model.getAppArgs_mkAppN, Model.getAppArgs, List.nil_append] at hall
      refine ⟨us', hfn', All2.of_get (hl.symm.trans hall.length) fun i a b ha hb => ?_⟩
      have hi : i < args₀.length := by have := getElem?_lt ha; omega
      have ha₀ : args₀[i]? = some args₀[i] := List.getElem?_eq_getElem hi
      exact (hs i a args₀[i] ha ha₀ rfl).rtrans hΔ (hall.get ha₀ hb)

theorem ERef.eval0 {e e' v} (h : ERef Δ 0 e e') (he : Eval Δ e v) :
    ∃ v', Eval Δ e' v' ∧ VSim Δ v v' := by
  have := h.2.2 [] rfl (by simp) v (by simpa [Model.instantiate, Model.instantiateAt_nil] using he)
  simpa [Model.instantiate, Model.instantiateAt_nil] using this

theorem Value.valueAt_of_getAppFn {ls : List Level} (h : Value Δ v) (hfn : v.getAppFn = .const k ls) :
    ∃ d, Δ k = some d ∧ d.valueAt (Model.getAppArgs v).length = true := by
  cases h with
  | const hd hv => cases hfn; exact ⟨_, hd, hv⟩
  | app _ hfn' hd hv =>
    simp only [Expr.getAppFn] at hfn
    rw [hfn'] at hfn; cases hfn
    exact ⟨_, hd, by simpa [Model.getAppArgs] using hv⟩
  | erased => simp at hfn
  | lit | lam | sort | forallE => simp [Expr.getAppFn] at hfn

-- Key Lemma of Howe's method: `Howe Δ 0` simulates `Eval Δ`.
mutual
theorem Howe.sim (hΔ : GoodΔ Δ) :
    ∀ {e v e'}, Eval Δ e v → Howe Δ 0 e e' → ∃ v', Eval Δ e' v' ∧ HoweV Δ v v'
  | _, _, _, .erased, hh => by
    cases hh with | mvar hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 .erased; exact ⟨v', hv', .erased hs⟩
  | _, _, _, .lit, hh => by
    cases hh with | lit hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 .lit; exact ⟨v', hv', .lit hs⟩
  | _, _, _, .sort, hh => by
    cases hh with | sort hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 .sort; exact ⟨v', hv', .sort hs⟩
  | _, _, _, .forallE, hh => by
    cases hh with | forallE ht hb hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 .forallE; exact ⟨v', hv', .forallE ht hb hs⟩
  | _, _, _, .lam, hh => by
    cases hh with | lam ht hb hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 .lam; exact ⟨v', hv', .lam ht hb hs⟩
  | _, _, _, .mdata h, hh => by
    cases hh with | mdata he hr =>
      obtain ⟨v₀, hv₀, hvv₀⟩ := Howe.sim hΔ h he
      obtain ⟨v', hv', hs⟩ := hr.eval0 (.mdata hv₀)
      exact ⟨v', hv', hvv₀.rtrans hΔ hs⟩
  | _, _, _, .letE h1 h2, hh => by
    cases hh with | letE ht hv hb hr =>
      obtain ⟨ve₀, hve₀, hve⟩ := Howe.sim hΔ h1 hv
      have hb' := Howe.subst1 hΔ hve.valueR (hve.toHowe hΔ) hb
      obtain ⟨v₀, hv₀, hvv₀⟩ := Howe.sim hΔ h2 hb'
      obtain ⟨v', hv', hs⟩ := hr.eval0 (.letE hve₀ hv₀)
      exact ⟨v', hv', hvv₀.rtrans hΔ hs⟩
  | _, _, _, .constErased hd, hh => by
    cases hh with | const hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 (.constErased hd); exact ⟨v', hv', .erased hs⟩
  | _, _, _, .constValue hd hval, hh => by
    cases hh with | const hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 (.constValue hd hval); exact ⟨v', hv', HoweV.of_vsim hΔ hs⟩
  | _, _, _, .const hd hc, hh => by
    cases hh with | const hr =>
      obtain ⟨v', hv', hs⟩ := hr.eval0 (.const hd hc); exact ⟨v', hv', HoweV.of_vsim hΔ hs⟩
  | _, _, _, .projErased hs, hh => by
    cases hh with | proj hsub hr =>
      obtain ⟨vs₀, hvs₀, hvs⟩ := Howe.sim hΔ hs hsub
      cases hvs.erased_inv
      obtain ⟨v', hv', hsim⟩ := hr.eval0 (.projErased hvs₀)
      exact ⟨v', hv', .erased hsim⟩
  | _, _, _, .proj hs hfn hd hi, hh => by
    rename_i v' e' s vs k us np nf i S
    cases hh with | proj hsub hr =>
      obtain ⟨vs₀, hvs₀, hvs⟩ := Howe.sim hΔ hs hsub
      have hsat : (Model.getAppArgs vs).length = np + nf := by
        sorry -- ONLY sorry: requires saturation premise in `Eval.proj`
      obtain ⟨us₀, hfn₀, hall⟩ := hvs.ctor_inv hΔ hfn hd hsat
      obtain ⟨w₀, hw₀, hvw⟩ := hall.get_left hi
      obtain ⟨v', hv', hsim⟩ := hr.eval0 (.proj hvs₀ hfn₀ hd hw₀)
      exact ⟨v', hv', hvw.rtrans hΔ hsim⟩
  | _, _, _, .app hf ha, hh => by
    cases hh with | app hhf hha hr =>
      obtain ⟨vf₀, hvf₀, hvf⟩ := Howe.sim hΔ hf hhf
      obtain ⟨r₃, hr₃, hvr₃⟩ := Howe.apply_sim hΔ ha hvf hha
      obtain ⟨v', hv', hs3⟩ := hr.eval0 (.app hvf₀ hr₃)
      exact ⟨v', hv', hvr₃.rtrans hΔ hs3⟩
termination_by structural _ _ _ h _ => h

theorem Howe.apply_sim (hΔ : GoodΔ Δ) :
    ∀ {vf a v vf₀ a₀}, Apply Δ vf a v → HoweV Δ vf vf₀ → Howe Δ 0 a a₀ →
      ∃ r, Apply Δ vf₀ a₀ r ∧ HoweV Δ v r
  | _, _, _, _, _, .beta ha1 hb, hvf, hha => by
    cases hvf with
    | constApp _ _ hfn => simp [Expr.getAppFn] at hfn
    | lam ht₁ hb₁ hsim =>
      obtain ⟨va₀, hva₀, hva⟩ := Howe.sim hΔ ha1 hha
      have hb' := Howe.subst1 hΔ hva.valueR (hva.toHowe hΔ) hb₁
      obtain ⟨r₁, hr₁, hvr₁⟩ := Howe.sim hΔ hb hb'
      cases hsim.unfold with
      | ctor _ _ _ _ hsc => obtain ⟨_, hfn, _⟩ := hsc; simp [Expr.getAppFn] at hfn
      | fn _ _ _ _ _ _ _ _ _ happ =>
        obtain ⟨r₂, hr₂, hs12⟩ := happ va₀ r₁ hva.closedR (.beta (Contextual.Value.eval hva.valueR) hr₁)
        obtain ⟨r₃, hr₃, hs23⟩ := Apply.eval_arg hΔ hsim.valueR hsim.closedR hha.closedR hva₀ hr₂
        exact ⟨r₃, hr₃, (hvr₁.rtrans hΔ hs12).rtrans hΔ hs23⟩
  | _, _, _, _, _, .erased ha1, hvf, hha => by
    cases hvf.erased_inv
    obtain ⟨va₀, hva₀, _⟩ := Howe.sim hΔ ha1 hha
    exact ⟨◾, .erased hva₀, .erased (VSim.refl hΔ .erased trivial)⟩
  | _, _, _, _, _, .value hfn hd harg hval, hvf, hha => by
    rename_i vf a vf₀ a₀ c d a' us
    cases hvf with
    | erased => simp at hfn
    | lit | sort | forallE | lam => simp [Expr.getAppFn] at hfn
    | constApp hvL hcvL hfn' hd' args₀ hl hargsS hargsL hsim =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      have hfn0 : (Model.mkAppN (.const c us) args₀).getAppFn = .const c us := Model.getAppFn_mkAppN
      have hargs0 : Model.getAppArgs (Model.mkAppN (.const c us) args₀) = args₀ := by
        simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
      obtain ⟨a₁, ha₀s, ha₀l⟩ := Howe.arg_sim hΔ harg hha
      have ha₀_cl : Closed a₁ := by
        cases hs : d.strictAt (Model.getAppArgs vf).length
        · rw [(ha₀l hs).1]; exact hha.closedR
        · exact (ha₀s hs).2.closedR
      have harg0 : Arg Δ (d.strictAt (Model.getAppArgs (Model.mkAppN (.const c us) args₀)).length) a₁ a₁ := by
        rw [hargs0, hl]
        cases hs : d.strictAt (Model.getAppArgs vf).length
        · exact Arg.lazy
        · exact .strict (Contextual.Value.eval (ha₀s hs).2.valueR)
      have happ1 : Apply Δ (Model.mkAppN (.const c us) args₀) a₁
          (.app (Model.mkAppN (.const c us) args₀) a₁) :=
        .value hfn0 hd harg0 (by rw [hargs0, hl]; exact hval)
      have hsc0 : ∀ k np nf, ¬ SatCtor Δ (Model.mkAppN (.const c us) args₀) k np nf := by
        rintro k np nf ⟨_, hk, hdk, hlen⟩
        rw [hfn0] at hk; cases hk; rw [hd] at hdk; cases hdk
        rw [hargs0, hl] at hlen; simp [CDecl.valueAt, hlen] at hval; omega
      have hun := hsim.unfold
      generalize hm0 : Model.mkAppN (.const c us) args₀ = m0 at hun hsc0 hfn0 happ1
      cases hun with
      | erased => simp at hfn0
      | lit | sort | forallE => simp [Expr.getAppFn] at hfn0
      | ctor _ _ _ _ hsc => exact absurd hsc (hsc0 _ _ _)
      | fn _ _ _ _ _ _ _ _ _ happ =>
        subst hm0
        obtain ⟨r₂, hr₂, hs12⟩ := happ a₁ _ ha₀_cl happ1
        have hfin : ∃ r₃, Apply Δ vf₀ a₀ r₃ ∧ VSim Δ (.app (Model.mkAppN (.const c us) args₀) a₁) r₃ := by
          cases hs : d.strictAt (Model.getAppArgs vf).length
          · obtain ⟨rfl, _⟩ := ha₀l hs; exact ⟨r₂, hr₂, hs12⟩
          · obtain ⟨hva₀, _⟩ := ha₀s hs
            obtain ⟨r₃, hr₃, hs23⟩ := Apply.eval_arg hΔ hsim.valueR hsim.closedR hha.closedR hva₀ hr₂
            exact ⟨r₃, hr₃, hs12.trans hΔ hs23⟩
        obtain ⟨r₃, hr₃, hs13⟩ := hfin
        have hhv : HoweV Δ (.app vf a') (.app (Model.mkAppN (.const c us) args₀) a₁) := by
          have hvL' : Value Δ (.app vf a') := Contextual.Apply.value (.value hfn hd harg hval) hvL
          have hcvL' : Closed (.app vf a') := applyClosed hΔ (.value hfn hd harg hval) hcvL hha.closedL
          refine .constApp hvL' hcvL' hfn hd (args₀ ++ [a₁]) (by simp [Model.getAppArgs, hl]) ?_ ?_ ?_
          · intro i x x₀ hx hx₀ hst
            simp only [Model.getAppArgs] at hx
            by_cases hlt : i < (Model.getAppArgs vf).length
            · rw [List.getElem?_append_left hlt] at hx
              rw [List.getElem?_append_left (by omega)] at hx₀
              exact hargsS i x x₀ hx hx₀ hst
            · have hi : i = (Model.getAppArgs vf).length := by have := getElem?_lt hx; simp at this; omega
              subst hi
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
              rw [List.getElem?_append_right (by omega), show (Model.getAppArgs vf).length - args₀.length = 0 by omega] at hx₀
              cases hx; cases hx₀; exact (ha₀s hst).2
          · intro i x x₀ hx hx₀ hst
            simp only [Model.getAppArgs] at hx
            by_cases hlt : i < (Model.getAppArgs vf).length
            · rw [List.getElem?_append_left hlt] at hx
              rw [List.getElem?_append_left (by omega)] at hx₀
              exact hargsL i x x₀ hx hx₀ hst
            · have hi : i = (Model.getAppArgs vf).length := by have := getElem?_lt hx; simp at this; omega
              subst hi
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
              rw [List.getElem?_append_right (by omega), show (Model.getAppArgs vf).length - args₀.length = 0 by omega] at hx₀
              cases hx; cases hx₀; exact (ha₀l hst).2
          · rw [Model.mkAppN_snoc]
            exact VSim.refl hΔ (Contextual.Apply.value happ1 hsim.valueL) (applyClosed hΔ happ1 hsim.closedL ha₀_cl)
        exact ⟨r₃, hr₃, hhv.rtrans hΔ hs13⟩
  | _, _, _, _, _, .const hfn hd harg hc, hvf, hha => by
    rename_i vf a v vf₀ a₀ c d a' us
    cases hvf with
    | erased => simp at hfn
    | lit | sort | forallE | lam => simp [Expr.getAppFn] at hfn
    | constApp hvL hcvL hfn' hd' args₀ hl hargsS hargsL hsim =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      have hfn0 : (Model.mkAppN (.const c us) args₀).getAppFn = .const c us := Model.getAppFn_mkAppN
      have hargs0 : Model.getAppArgs (Model.mkAppN (.const c us) args₀) = args₀ := by
        simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
      obtain ⟨a₁, ha₀s, ha₀l⟩ := Howe.arg_sim hΔ harg hha
      have ha₀_cl : Closed a₁ := by
        cases hs : d.strictAt (Model.getAppArgs vf).length
        · rw [(ha₀l hs).1]; exact hha.closedR
        · exact (ha₀s hs).2.closedR
      have harg0 : Arg Δ (d.strictAt (Model.getAppArgs (Model.mkAppN (.const c us) args₀)).length) a₁ a₁ := by
        rw [hargs0, hl]
        cases hs : d.strictAt (Model.getAppArgs vf).length
        · exact Arg.lazy
        · exact .strict (Contextual.Value.eval (ha₀s hs).2.valueR)
      obtain ⟨r₁, hcall1, hvr₁⟩ := Howe.call_sim hΔ hc rfl hd hfn hcvL (argClosed hΔ harg hha.closedL)
        hl hargsS hargsL (fun hs => (ha₀s hs).2) (fun hs => (ha₀l hs).2)
      have happ1 : Apply Δ (Model.mkAppN (.const c us) args₀) a₁ r₁ := .const hfn0 hd harg0 hcall1
      have hsc0 : ∀ k np nf, ¬ SatCtor Δ (Model.mkAppN (.const c us) args₀) k np nf := by
        rintro k np nf ⟨us', hk, hdk, hlen⟩
        exact absurd happ1 (SatCtor.no_apply ⟨us', hk, hdk, hlen⟩)
      have hun := hsim.unfold
      generalize hm0 : Model.mkAppN (.const c us) args₀ = m0 at hun hsc0 hfn0 happ1
      cases hun with
      | erased => simp at hfn0
      | lit | sort | forallE => simp [Expr.getAppFn] at hfn0
      | ctor _ _ _ _ hsc => exact absurd hsc (hsc0 _ _ _)
      | fn _ _ _ _ _ _ _ _ _ happ =>
        subst hm0
        obtain ⟨r₂, hr₂, hs12⟩ := happ a₁ r₁ ha₀_cl happ1
        have hfin : ∃ r₃, Apply Δ vf₀ a₀ r₃ ∧ VSim Δ r₁ r₃ := by
          cases hs : d.strictAt (Model.getAppArgs vf).length
          · obtain ⟨rfl, _⟩ := ha₀l hs; exact ⟨r₂, hr₂, hs12⟩
          · obtain ⟨hva₀, _⟩ := ha₀s hs
            obtain ⟨r₃, hr₃, hs23⟩ := Apply.eval_arg hΔ hsim.valueR hsim.closedR hha.closedR hva₀ hr₂
            exact ⟨r₃, hr₃, hs12.trans hΔ hs23⟩
        obtain ⟨r₃, hr₃, hs13⟩ := hfin
        exact ⟨r₃, hr₃, hvr₁.rtrans hΔ hs13⟩
termination_by structural _ _ _ _ _ h _ _ => h

theorem Howe.arg_sim (hΔ : GoodΔ Δ) :
    ∀ {s a a' a₀}, Arg Δ s a a' → Howe Δ 0 a a₀ →
      ∃ a₁, (s = true → Eval Δ a₀ a₁ ∧ HoweV Δ a' a₁) ∧ (s = false → a₁ = a₀ ∧ Howe Δ 0 a' a₁)
  | _, _, _, _, .strict h1, hha => by
    obtain ⟨va₀, hva₀, hva⟩ := Howe.sim hΔ h1 hha
    exact ⟨va₀, fun _ => ⟨hva₀, hva⟩, fun h => by cases h⟩
  | _, _, _, _, .lazy, hha => ⟨_, (fun h => by cases h), fun _ => ⟨rfl, hha⟩⟩
termination_by structural _ _ _ _ h _ => h

theorem Howe.call_sim (hΔ : GoodΔ Δ) :
    ∀ {d e v vf a' c us args₀ a₁}, Call Δ d e v → e = .app vf a' → Δ c = some d →
      vf.getAppFn = .const c us → Closed vf → Closed a' →
      args₀.length = (Model.getAppArgs vf).length →
      (∀ (i : Nat) x x₀, (Model.getAppArgs vf)[i]? = some x → args₀[i]? = some x₀ →
        d.strictAt i = true → HoweV Δ x x₀) →
      (∀ (i : Nat) x x₀, (Model.getAppArgs vf)[i]? = some x → args₀[i]? = some x₀ →
        d.strictAt i = false → Howe Δ 0 x x₀) →
      (d.strictAt (Model.getAppArgs vf).length = true → HoweV Δ a' a₁) →
      (d.strictAt (Model.getAppArgs vf).length = false → Howe Δ 0 a' a₁) →
      ∃ r₁, Call Δ d (.app (Model.mkAppN (.const c us) args₀) a₁) r₁ ∧ HoweV Δ v r₁
  | d, _, v, vf, a', c, us, args₀, a₁, .delta (x := r) hdel he, heq, hd, hfn, hcvL, hca', hl, hargsS, hargsL, haS, haL => by
    have hstep : ∃ r₀, Delta d (.app (Model.mkAppN (.const c us) args₀) a₁) r₀ ∧ Howe Δ 0 r r₀ := by
      cases heq
      have hfn0 : (Model.mkAppN (.const c us) args₀).getAppFn = .const c us := Model.getAppFn_mkAppN
      have hargs0 : Model.getAppArgs (Model.mkAppN (.const c us) args₀) = args₀ := by
        simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
      have hall_args : All2 (Howe Δ 0) (Model.getAppArgs vf ++ [a']) (args₀ ++ [a₁]) := by
        refine All2.append (All2.of_get hl.symm fun i x y hx hy => ?_) (.cons ?_ .nil)
        · cases hs : d.strictAt i
          · exact hargsL i x y hx hy hs
          · exact (hargsS i x y hx hy hs).toHowe hΔ
        · cases hs : d.strictAt (Model.getAppArgs vf).length
          · exact haL hs
          · exact (haS hs).toHowe hΔ
      cases hdel with
      | defn hn =>
        rename_i n ps body
        have hlv : Model.getAppLevels (.app (Model.mkAppN (.const c us) args₀) a₁) = us :=
          Model.getAppLevels_eq hfn0
        have hlv1 : Model.getAppLevels (.app vf a') = us := Model.getAppLevels_eq hfn
        have hbody : Howe Δ 0 (Model.instantiateLevelParams ps us body)
            (Model.instantiateLevelParams ps us body) :=
          Howe.refl hΔ (hΔ.defn hd).instantiateLevelParams
        refine ⟨_, .defn (by simp [Model.getAppArgs, hargs0, hl]; simpa [Model.getAppArgs] using hn), ?_⟩
        simpa [hlv, hlv1, Model.getAppArgs, hargs0] using Howe.mkAppN hΔ hbody hall_args
      | prim hn hrun =>
        rename_i n run
        have hrun0 := hΔ.primSim hd _ (args₀ ++ [a₁]) _ (by
          intro i x y hx hy l rfl
          simp only [Model.getAppArgs] at hx
          by_cases hlt : i < (Model.getAppArgs vf).length
          · rw [List.getElem?_append_left hlt] at hx
            rw [List.getElem?_append_left (by omega)] at hy
            exact (hargsS i _ y hx hy rfl).lit_inv
          · have hi : i = (Model.getAppArgs vf).length := by have := getElem?_lt hx; simp at this; omega
            subst hi
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
            rw [List.getElem?_append_right (by omega), show (Model.getAppArgs vf).length - args₀.length = 0 by omega] at hy
            cases hx; cases hy
            exact (haS rfl).lit_inv) (by simp [Model.getAppArgs, hl]) hrun
        refine ⟨_, .prim (by simp [Model.getAppArgs, hargs0, hl]; simpa [Model.getAppArgs] using hn)
          (by simpa [Model.getAppArgs, hargs0] using hrun0), ?_⟩
        exact Howe.refl hΔ (hΔ.primClosed hd _ _ (Closed.getAppArgs (show Closed (.app vf a') from ⟨hcvL, hca'⟩)) hrun)
    obtain ⟨r₀, hdel₀, hrr₀⟩ := hstep
    obtain ⟨r₁, hr₁, hvr₁⟩ := Howe.sim hΔ he hrr₀
    exact ⟨r₁, .delta hdel₀ hr₁, hvr₁⟩
  | d, _, v, vf, a', c, us, args₀, a₁, .iota (x := r) hiota he, heq, hd, hfn, _, _, hl, hargsS, hargsL, haS, haL => by
    have hstep : ∃ r₀, Iota d (.app (Model.mkAppN (.const c us) args₀) a₁) r₀ ∧ Howe Δ 0 r r₀ := by
      cases heq
      have hargs0 : Model.getAppArgs (Model.mkAppN (.const c us) args₀) = args₀ := by
        simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
      have hall_args : All2 (Howe Δ 0) (Model.getAppArgs vf ++ [a']) (args₀ ++ [a₁]) := by
        refine All2.append (All2.of_get hl.symm fun i x y hx hy => ?_) (.cons ?_ .nil)
        · cases hs : d.strictAt i
          · exact hargsL i x y hx hy hs
          · exact (hargsS i x y hx hy hs).toHowe hΔ
        · cases hs : d.strictAt (Model.getAppArgs vf).length
          · exact haL hs
          · exact (haS hs).toHowe hΔ
      have hget_maj : ∀ {np ni ks} (hd_eq : d = .cases np ni ks) {vm},
          (Model.getAppArgs vf ++ [a'])[np + 1 + ni]? = some vm →
          ∃ vm₀, (args₀ ++ [a₁])[np + 1 + ni]? = some vm₀ ∧ HoweV Δ vm vm₀ := by
        intro np ni ks hd_eq vm hvm
        subst hd_eq
        have hlt := getElem?_lt hvm
        by_cases h1 : np + 1 + ni < (Model.getAppArgs vf).length
        · rw [List.getElem?_append_left h1] at hvm
          have h1' : np + 1 + ni < args₀.length := by omega
          have hm0 : (args₀ ++ [a₁])[np + 1 + ni]? = some args₀[np + 1 + ni] := by
            rw [List.getElem?_append_left h1', List.getElem?_eq_getElem h1']
          exact ⟨_, hm0, hargsS (np + 1 + ni) vm args₀[np + 1 + ni] hvm (List.getElem?_eq_getElem h1') (by simp [CDecl.strictAt])⟩
        · have heq : np + 1 + ni = (Model.getAppArgs vf).length := by simp at hlt; omega
          rw [heq] at hvm ⊢
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hvm
          cases hvm
          refine ⟨a₁, ?_, haS (by simp [CDecl.strictAt, heq])⟩
          rw [List.getElem?_append_right (by omega), show (Model.getAppArgs vf).length - args₀.length = 0 by omega]; rfl
      cases hiota with
      | ctor h1 h2 h3 h4 h5 h6 h7 =>
        obtain ⟨vm₀, hvm₀, hvm⟩ := hget_maj rfl h2
        have hmem := idxOf?_mem h4 h5
        obtain ⟨dk, hdk, hvk⟩ := Value.valueAt_of_getAppFn hvm.valueL h3
        rw [h6] at hvk
        cases hΔ.alts hd hmem hdk hvk
        obtain ⟨us₀, hfn_vm, hfields⟩ := hvm.ctor_inv hΔ h3 hdk h6
        obtain ⟨min₀, hmin₀, hmin⟩ := hall_args.get_left h7
        exact ⟨_, .ctor (by simp [Model.getAppArgs, hargs0, hl]; simpa [Model.getAppArgs] using h1)
          (by simpa [Model.getAppArgs, hargs0] using hvm₀) hfn_vm h4 h5
          (by rw [← hfields.length]; exact h6) (by simpa [Model.getAppArgs, hargs0] using hmin₀),
          Howe.mkAppN hΔ hmin (hfields.drop.imp fun _ _ h => h.toHowe hΔ)⟩
      | erased h1 h2 h3 h4 =>
        obtain ⟨vm₀, hvm₀, hvm⟩ := hget_maj rfl h2
        cases hvm.erased_inv
        obtain ⟨min₀, hmin₀, hmin⟩ := hall_args.get_left h4
        exact ⟨_, .erased (by simp [Model.getAppArgs, hargs0, hl]; simpa [Model.getAppArgs] using h1)
          (by simpa [Model.getAppArgs, hargs0] using hvm₀) h3 (by simpa [Model.getAppArgs, hargs0] using hmin₀),
          Howe.mkAppN hΔ hmin (All2.of_get rfl fun _ a b ha hb => by
            rw [List.eq_of_mem_replicate (List.mem_of_getElem? ha),
                List.eq_of_mem_replicate (List.mem_of_getElem? hb)]
            exact Howe.refl hΔ trivial)⟩
      | lit h1 h2 h3 h4 =>
        rename_i _ _ m minor _
        obtain ⟨vm₀, hvm₀, hvm⟩ := hget_maj rfl h2
        cases hvm.lit_inv
        obtain ⟨min₀, hmin₀, hmin⟩ := hall_args.get_left h4
        refine ⟨_, .lit (by simp [Model.getAppArgs, hargs0, hl]; simpa [Model.getAppArgs] using h1)
          (by simpa [Model.getAppArgs, hargs0] using hvm₀) h3 (by simpa [Model.getAppArgs, hargs0] using hmin₀), ?_⟩
        split
        · exact hmin
        · exact .app hmin (Howe.refl hΔ trivial) (ERef.refl hΔ ⟨hmin.closedR, trivial⟩)
    obtain ⟨r₀, hiota₀, hrr₀⟩ := hstep
    obtain ⟨r₁, hr₁, hvr₁⟩ := Howe.sim hΔ he hrr₀
    exact ⟨r₁, .iota hiota₀ hr₁, hvr₁⟩
termination_by structural _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h
end

/-- `HoweV` is a simulation, so `HoweV ⊆ VSim`! -/
theorem HoweV.vsim (hΔ : GoodΔ Δ) {v v'} (h : HoweV Δ v v') : VSim Δ v v' := by
  refine VSim.coind (HoweV Δ) ?_ h
  intro x y hxy
  by_cases h1 : x = ◾
  · subst h1; cases hxy.erased_inv; exact .erased
  by_cases h2 : ∃ l, x = .lit l
  · obtain ⟨l, rfl⟩ := h2; cases hxy.lit_inv; exact .lit
  by_cases h3 : ∃ u, x = .sort u
  · obtain ⟨u, rfl⟩ := h3
    cases hxy with
    | sort hs =>
      cases hs.unfold with
      | sort => exact .sort
      | ctor _ _ _ _ hsc => obtain ⟨_, hf, _⟩ := hsc; simp [Expr.getAppFn] at hf
      | fn _ _ _ _ _ _ h3' => exact absurd rfl (h3' _)
    | constApp _ _ hf => simp [Expr.getAppFn] at hf
  by_cases h4 : ∃ n t b bi, x = .forallE n t b bi
  · obtain ⟨n, t, b, bi, rfl⟩ := h4
    cases hxy with
    | forallE ht hb hs =>
      cases hs.unfold with
      | forallE _ hc2 => exact .forallE ⟨ht.closedL, hb.closedL⟩ hc2
      | ctor _ _ _ _ hsc => obtain ⟨_, hf, _⟩ := hsc; simp [Expr.getAppFn] at hf
      | fn _ _ _ _ _ _ _ h4' => exact absurd rfl (h4' _ _ _ _)
    | constApp _ _ hf => simp [Expr.getAppFn] at hf
  by_cases h5 : ∃ k np nf, SatCtor Δ x k np nf
  · obtain ⟨k, np, nf, us, hfn, hd, hlen⟩ := h5
    obtain ⟨us', hfn', hall⟩ := hxy.ctor_inv hΔ hfn hd hlen
    exact .ctor hxy.valueL hxy.closedL hxy.valueR hxy.closedR
      ⟨us, hfn, hd, hlen⟩ ⟨us', hfn', hd, hall.length.symm.trans hlen⟩ hall
  · refine .fn hxy.valueL hxy.closedL hxy.valueR hxy.closedR h1
      (fun l h => h2 ⟨l, h⟩) (fun u h => h3 ⟨u, h⟩)
      (fun n t b bi h => h4 ⟨n, t, b, bi, h⟩) (fun k np nf h => h5 ⟨k, np, nf, h⟩)
      fun a r hca happ => ?_
    have heval : Eval Δ (.app x a) r := .app (Contextual.Value.eval hxy.valueL) happ
    have hhowe : Howe Δ 0 (.app x a) (.app y a) :=
      .app (hxy.toHowe hΔ) (Howe.refl hΔ hca) (ERef.refl hΔ ⟨hxy.closedR, hca⟩)
    obtain ⟨r', hr', hvr'⟩ := Howe.sim hΔ heval hhowe
    cases hr' with
    | app hf' ha' =>
      cases Eval.det (Contextual.Value.eval hxy.valueR) hf'
      exact ⟨r', ha', hvr'⟩

theorem Howe.substList (hΔ : GoodΔ Δ) :
    ∀ {n e e' vs}, vs.length = n → (∀ u ∈ vs, Value Δ u ∧ Closed u) →
      Howe Δ n e e' → Howe Δ 0 (Model.instantiate e vs) (Model.instantiate e' vs) := by
  intro n e e' vs hl hvs h
  induction vs using OpSem.LCNF.list_snoc_induction generalizing n e e' with
  | nil =>
    cases hl
    simpa [Model.instantiate, Model.instantiateAt_nil] using h
  | snoc vs u ih =>
    simp only [List.length_append, List.length_singleton] at hl
    subst hl
    have hu := hvs u (by simp)
    have hsub := Howe.subst1 hΔ hu.1 (Howe.refl hΔ hu.2) h
    have hih := ih rfl (fun w hw => hvs w (by simp [hw])) hsub
    simp only [Model.instantiate] at hih ⊢
    rw [← Nat.zero_add vs.length, Model.instantiateAt_append, Model.instantiateAt_append] at hih
    exact hih

/-- Fundamental theorem of Howe's method: `Howe ⊆ ERef`! -/
theorem Howe.eref (hΔ : GoodΔ Δ) {n e e'} (h : Howe Δ n e e') : ERef Δ n e e' :=
  ⟨h.closedL, h.closedR, fun vs hl hvs v he => by
    obtain ⟨v', hv', hvv'⟩ := Howe.sim hΔ he (h.substList hΔ hl hvs)
    exact ⟨v', hv', hvv'.vsim hΔ⟩⟩

/-- Full congruence of `ERef`! -/
theorem ERef.app (hΔ : GoodΔ Δ) {n f f' a a'} (hf : ERef Δ n f f') (ha : ERef Δ n a a') :
    ERef Δ n (.app f a) (.app f' a') :=
  (Howe.app (Howe.of_eref hΔ hf) (Howe.of_eref hΔ ha) (ERef.refl hΔ ⟨hf.2.1, ha.2.1⟩)).eref hΔ

theorem ERef.lam (hΔ : GoodΔ Δ) {n t t' b b'} (ht : ERef Δ n t t') (hb : ERef Δ (n + 1) b b') :
    ERef Δ n (.lam nm t b bi) (.lam nm t' b' bi) :=
  (Howe.lam (Howe.of_eref hΔ ht) (Howe.of_eref hΔ hb) (ERef.refl hΔ ⟨ht.2.1, hb.2.1⟩)).eref hΔ

theorem ERef.forallE (hΔ : GoodΔ Δ) {n t t' b b'} (ht : ERef Δ n t t') (hb : ERef Δ (n + 1) b b') :
    ERef Δ n (.forallE nm t b bi) (.forallE nm t' b' bi) :=
  (Howe.forallE (Howe.of_eref hΔ ht) (Howe.of_eref hΔ hb) (ERef.refl hΔ ⟨ht.2.1, hb.2.1⟩)).eref hΔ

theorem ERef.letE (hΔ : GoodΔ Δ) {n t t' v v' b b'} (ht : ERef Δ n t t') (hv : ERef Δ n v v')
    (hb : ERef Δ (n + 1) b b') :
    ERef Δ n (.letE nm t v b nd) (.letE nm t' v' b' nd) :=
  (Howe.letE (Howe.of_eref hΔ ht) (Howe.of_eref hΔ hv) (Howe.of_eref hΔ hb)
    (ERef.refl hΔ ⟨ht.2.1, hv.2.1, hb.2.1⟩)).eref hΔ

theorem ERef.mdata (hΔ : GoodΔ Δ) {n e e'} (he : ERef Δ n e e') :
    ERef Δ n (.mdata m e) (.mdata m e') :=
  (Howe.mdata (Howe.of_eref hΔ he) (ERef.refl hΔ he.2.1)).eref hΔ

theorem ERef.proj (hΔ : GoodΔ Δ) {n s s'} (hs : ERef Δ n s s') :
    ERef Δ n (.proj S i s) (.proj S i s') :=
  (Howe.proj (Howe.of_eref hΔ hs) (ERef.refl hΔ hs.2.1)).eref hΔ

/-- Substitution of ANY two closed expressions related by `ERef` (even non-values!) into any context `b`! -/
theorem ERef.subst_closed_expr (hΔ : GoodΔ Δ) {a a' : Expr} (ha : ERef Δ 0 a a') :
    ∀ {k b}, ClosedAt (k + 1) b →
      ERef Δ k (Model.instantiateAt [a] k b) (Model.instantiateAt [a'] k b) := by
  intro k b hb
  induction b generalizing k with
  | bvar i =>
    simp only [ClosedAt] at hb
    simp only [Model.instantiateAt]
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte]; exact ERef.refl hΔ hlt
    · simp only [hlt, ↓reduceIte]
      have heq : i - k = 0 := by omega
      simp only [heq, List.getElem?_cons_zero, ha.1.liftLooseBVars_eq, ha.2.1.liftLooseBVars_eq]
      exact ha.mono (Nat.zero_le k)
  | app f x ihf ihx => exact ERef.app hΔ (ihf hb.1) (ihx hb.2)
  | lam _ t b _ iht ihb => exact ERef.lam hΔ (iht hb.1) (ihb hb.2)
  | forallE _ t b _ iht ihb => exact ERef.forallE hΔ (iht hb.1) (ihb hb.2)
  | letE _ t v b _ iht ihv ihb => exact ERef.letE hΔ (iht hb.1) (ihv hb.2.1) (ihb hb.2.2)
  | mdata _ e ih => exact ERef.mdata hΔ (ih hb)
  | proj _ _ e ih => exact ERef.proj hΔ (ih hb)
  | _ => exact ERef.refl hΔ trivial

/-- Closed β-reduction with arbitrary unevaluated `a` (works with duplication AND under lambdas!). -/
theorem ERef.beta0 (hΔ : GoodΔ Δ) {t b a : Expr} (hct : Closed t) (hcb : ClosedAt 1 b) (hca : Closed a) :
    ERef Δ 0 (.app (.lam nm t b bi) a) (Model.instantiate1 b a) := by
  refine ⟨⟨⟨hct, hcb⟩, hca⟩, hcb.instantiateAt (by simp [hca]), fun vs hl _ v he => ?_⟩
  cases List.eq_nil_of_length_eq_zero hl
  simp only [Model.instantiate, Model.instantiateAt_nil] at he ⊢
  cases he with
  | app hf ha =>
    cases hf
    cases ha with
    | beta ha1 hb =>
      have hva_cl := evalClosed hΔ ha1 hca
      have href : ERef Δ 0 _ a :=
        ⟨hva_cl, hca, fun us hus _ r hr => by
          cases List.eq_nil_of_length_eq_zero hus
          simp only [Model.instantiate, Model.instantiateAt_nil] at hr ⊢
          cases Eval.det (Contextual.Value.eval (Contextual.Eval.value ha1)) hr
          exact ⟨_, ha1, VSim.refl hΔ (Contextual.Eval.value ha1) hva_cl⟩⟩
      exact (ERef.subst_closed_expr hΔ href (k := 0) hcb).eval0 hb
    | value hfn | const hfn => simp [Expr.getAppFn] at hfn

/-- Closed ζ-sharing: `b[a] ⊑ let y := a; b` whenever evaluating `b[a]` guarantees `a` evaluates
    (works even for `(g x, fun z => g x)`!). -/
theorem ERef.zeta0 (hΔ : GoodΔ Δ) {t b a : Expr} (hct : Closed t) (hcb : ClosedAt 1 b) (hca : Closed a)
    (heval_a : ∀ v, Eval Δ (Model.instantiate1 b a) v → ∃ va, Eval Δ a va) :
    ERef Δ 0 (Model.instantiate1 b a) (.letE nm t a b nd) := by
  refine ⟨hcb.instantiateAt (by simp [hca]), ⟨hct, hca, hcb⟩, fun vs hl _ v he => ?_⟩
  cases List.eq_nil_of_length_eq_zero hl
  simp only [Model.instantiate, Model.instantiateAt_nil] at he ⊢
  obtain ⟨va, hva⟩ := heval_a v he
  have hva_cl := evalClosed hΔ hva hca
  have href : ERef Δ 0 a va :=
    ⟨hca, hva_cl, fun us hus _ r hr => by
      cases List.eq_nil_of_length_eq_zero hus
      simp only [Model.instantiate, Model.instantiateAt_nil] at hr ⊢
      cases Eval.det hva hr
      exact ⟨va, Contextual.Value.eval (Contextual.Eval.value hva),
        VSim.refl hΔ (Contextual.Eval.value hva) hva_cl⟩⟩
  obtain ⟨v', hv', hsim⟩ := (ERef.subst_closed_expr hΔ href (k := 0) hcb).eval0 he
  exact ⟨v', .letE hva hv', hsim⟩

end OpSem.Howe

#print axioms OpSem.Howe.VSim.trans
#print axioms OpSem.Howe.Howe.subst1
#print axioms OpSem.Howe.Apply.eval_arg
#print axioms OpSem.Howe.ERef.app
#print axioms OpSem.Howe.ERef.lam
#print axioms OpSem.Howe.ERef.letE
#print axioms OpSem.Howe.ERef.beta0
#print axioms OpSem.Howe.ERef.zeta0
