import OpSem.LCNF.Beta
open Lean Lean.Compiler.LCNF Relation OpSem.Contextual

namespace OpSem.LCNF

variable {Δ : Name → Option CDecl} {R : Expr → Prop} {Γ : Name → Option LDecl} {σ σ' : Env}
  {ps ys L : List FVarId} {ws acc : List LVal} {as xs : List LArg} {us vs : List Expr}

def Vars (L : List FVarId) (xs : List LArg) : Prop := ∀ x ∈ xs, ∀ y ∈ LArg.vars x, y ∈ L

theorem Vars.mono (h : Vars L xs) : Vars (L' ++ L) xs :=
  fun x hx y hy => List.mem_append_right _ (h x hx y hy)

theorem Vars.fvars : Vars (ps ++ L) (ps.map .fvar) := by
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  simp only [LArg.vars, List.mem_singleton] at hy
  exact List.mem_append_left _ (hy ▸ hp)

theorem Vars.append (h : Vars L xs) (h' : Vars L as) : Vars L (xs ++ as) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem Vars.reverse (h : Vars L xs) : Vars L xs.reverse := fun x hx => h x (by simpa using hx)

def Agree (L : List FVarId) (σ σ' : Env) : Prop := ∀ y ∈ L, σ' y = σ y

theorem Agree.venv (h : Agree L σ σ') (hE : VEnv Δ R Γ σ xs vs) (hV : Vars L xs) :
    VEnv Δ R Γ σ' xs vs := hE.agree fun x hx y hy => h y (hV x hx y hy)

theorem Agree.trans (h : Agree L σ σ') (h' : Agree (L' ++ L) σ' σ'') : Agree L σ σ'' :=
  fun y hy => (h' y (List.mem_append_right _ hy)).trans (h y hy)

theorem Agree.set (h : x ∉ L) : Agree L σ (Env.set σ x w) := by
  intro y hy
  have : y ≠ x := fun e => h (e ▸ hy)
  simp [Env.set, this]

theorem Agree.bind (h : Fresh L ps) : Agree L σ (Env.bind σ ps ws) :=
  fun y hy => Env.bind_notMem fun hp => h.2 y hp hy

@[simp] theorem Env.set_self : Env.set σ x w x = some w := by simp [Env.set]

inductive HeadVal (Γ : Name → Option LDecl) (σ : Env) : Head → LVal → Prop
  | const {us : List Level} : Start Γ c w → HeadVal Γ σ (.const c us) w
  | fvar : σ x = some w → HeadVal Γ σ (.fvar x) w

theorem HeadVal.agree (h : HeadVal Γ σ hd w) (ha : ∀ y ∈ hd.vars, σ' y = σ y) :
    HeadVal Γ σ' hd w := by
  cases h with
  | const h => exact .const h
  | fvar h => exact .fvar ((ha _ (by simp [Head.vars])).trans h)

theorem HeadVal.eval (h : HeadVal Γ σ hd w₀) (hs : as.mapM (Env.arg σ) = some ws)
    (ha : ApplyL Γ w₀ ws w) : EvalV Γ σ (hd.value as) w := by
  cases h with
  | const h => exact .const (by simpa using hs) h ha
  | fvar h => exact .fvar h (by simpa using hs) ha

def ArgSim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (L : List FVarId) (σ : Env)
    (x : LArg) (k c : Code .pure) (v : Expr) : Prop :=
  ∃ σ' w, Agree L σ σ' ∧ Env.arg σ' x = some w ∧ VRel Δ R Γ v w ∧ ∀ r, EvalC Γ σ' k r → EvalC Γ σ c r

def FnSim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (L : List FVarId) (σ : Env)
    (h : Head) (as : List LArg) (k c : Code .pure) (v : Expr) : Prop :=
  ∃ σ' w₀ ws w, Agree L σ σ' ∧ HeadVal Γ σ' h w₀ ∧ as.mapM (Env.arg σ') = some ws ∧
    ApplyL Γ w₀ ws w ∧ VRel Δ R Γ v w ∧ ∀ r, EvalC Γ σ' k r → EvalC Γ σ c r

def CodeSim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (σ : Env) (J : Cont)
    (c : Code .pure) (v : Expr) : Prop :=
  ∃ w, VRel Δ R Γ v w ∧ ∀ r, Resume Γ σ J w r → EvalC Γ σ c r

/-- Each translation of `E` computes a value that represents the value of `E`. -/
structure Sim (Δ : Name → Option CDecl) (R : Expr → Prop) (Γ : Name → Option LDecl) (E : Expr) : Prop where
  arg {L xs σ e vs x k c v} : E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs →
    TrArg Δ R L xs e x k c → ArgSim Δ R Γ L σ x k c v
  fn {L xs σ e vs h as k c v} : E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs →
    TrFn Δ R L xs e h as k c → FnSim Δ R Γ L σ h as k c v
  code {L xs σ e vs J c v} : E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs →
    (∀ y ∈ J.vars, y ∈ L) → TrCode Δ R L xs e J c → CodeSim Δ R Γ σ J c v

theorem Callable.strictAt (h : Callable d) : d.strictAt i = true := by cases h <;> rfl

theorem DRel.valueAt (h : DRel Δ R Γ d d') : d'.valueAt n = d.valueAt n := by
  cases h with
  | defn h => simp [LDecl.valueAt, LDecl.arity, h]
  | ctor => rfl
  | prim => rfl

theorem VRel.callable {us : List Level} : ∀ {v w}, VRel Δ R Γ v w → v.getAppFn = .const c us → Δ c = some d →
    Callable d
  | _, _, .erased, hfn, _ | _, _, .nat, hfn, _ | _, _, .str, hfn, _ => by
    simp [Expr.getAppFn] at hfn
  | _, _, .const _ hfn' hd' hc _ _, hfn, hd => by
    rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'; exact hc
  | _, _, .clo (ts := ts) _ _ hp hl _ _ _ _ _, hfn, _ => by
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => simp [Model.lams, Model.instantiate, Model.instantiateAt, Expr.getAppFn] at hfn
  | _, _, .delay (n := n) _ _ _ hv _, hfn, hd =>
    VRel.callable (hv (List.replicate (n + 1) .erased) (by simp)) hfn hd

theorem Call.sim (hΓ : ΔRel Δ R Γ) (hd : Δ c = some d) (hcl : Callable d)
    {ls : List Level} (hRc : R (.const c ls)) (hRx : ∀ x, Delta d e x → R x)
    (hws : VRels Δ R Γ (Model.getAppArgs e) ws) (hc : Call Δ d e v)
    (hG : ∀ x, Delta d e x → Good Δ (Sim Δ R Γ) x) :
    ∃ d' w, Γ c = some d' ∧ CallC Γ d' ws w ∧ VRel Δ R Γ v w := by
  obtain ⟨d', hd', hr⟩ := hΓ.decl hd hcl hRc
  cases hc with
  | iota h => cases h; all_goals cases hcl
  | delta h hx =>
    have hG := hG _ h
    have hRv := hRx _ h
    cases h with
    | defn hn =>
      cases hr with
      | defn hl hnd ht =>
        obtain ⟨ts, b, he, hts, ht⟩ := ht (Model.getAppLevels e)
        rw [he] at hx hG
        obtain ⟨hx, hG'⟩ := Eval.lams_beta (P := Sim Δ R Γ) (hts.trans hn.symm) hws.value hx
        obtain ⟨w, hw, hr⟩ := (hG' hG).1.code (σ := Env.bind (fun _ => none) _ ws) (J := .ret) rfl hx
          (VEnv.ofBind hnd (hl.trans hn.symm) hws).reverse
          (by simpa using (Vars.fvars (L := [])).reverse) (by simp [Cont.vars])
          (by simpa using ht)
        exact ⟨_, w, hd', .code (by rw [← hws.length, hn, hl]) (hr _ .ret), hw⟩
    | prim hn hrun =>
      cases hr with
      | prim h =>
        obtain ⟨w, hw, hv⟩ := h _ _ _ hws hrun hRv
        cases Eval.of_value hv.value hx
        exact ⟨_, w, hd', .prim (by rw [← hws.length, hn]) hw, hv⟩

theorem VRel.apply (hΓ : ΔRel Δ R Γ) (hS : ∀ {y e}, R e → Sub Δ y e → R y) (hr : R (.app f a)) (hf : Eval Δ f v)
    (ha : Eval Δ a va) (hwa : VRel Δ R Γ va wa)
    (hG : ∀ y, Sub Δ y (.app f a) → Good Δ (Sim Δ R Γ) y) :
    ∀ {w v'}, VRel Δ R Γ v w → Apply Δ v a v' → ∃ w', Apply1 Γ w wa w' ∧ VRel Δ R Γ v' w'
  | _, _, .erased, h => by
    cases h with
    | erased => exact ⟨_, .erased, .erased⟩
    | value hfn | const hfn => simp at hfn
  | _, _, .nat, h | _, _, .str, h => by
    cases h with
    | value hfn | const hfn => simp [Expr.getAppFn] at hfn
  | _, _, 
    .const (ws := ws) hv hfn hd hc hRc hws, h => by
    cases h with
    | beta => simp [Expr.getAppFn] at hfn
    | erased => simp at hfn
    | value hfn' hd' ha' hv' =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      rw [hc.strictAt] at ha'
      cases ha' with
      | strict ha' =>
        cases Eval.det ha ha'
        obtain ⟨d', hd', hr⟩ := hΓ.decl hd hc hRc
        refine ⟨_, .value hd' (by rw [hr.valueAt, ← hws.length]; exact hv'),
          .const (.app hv hfn hd hv' fun _ => hwa.value) hfn hd hc hRc
            (hws.append (.cons hwa .nil))⟩
    | const hfn' hd' ha' hc' =>
      have hs := fun x => Sub.red (x := x) hf hfn' hd' ha'
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      rw [hc.strictAt] at ha'
      cases ha' with
      | strict ha' =>
        cases Eval.det ha ha'
        obtain ⟨d', w, hd', hw, hr⟩ := Call.sim hΓ hd hc hRc (fun x hx => hS ‹_› (hs _ (.inl hx)))
          (e := .app v va) (ws := ws ++ [wa]) (hws.append (.cons hwa .nil)) hc' fun x hx => hG _ (hs _ (.inl hx))
        exact ⟨w, .call hd' hw, hr⟩
  | _, _, .clo (ps' := ps') (ts := ts) (acc := acc) (ps := ps) (σ := σ) (b := b) (vs := vs) (xs := xs) (L := L) (c := code) hE hdr hp hl hn hx hV hL ht, h => by
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts =>
    obtain ⟨n, t, bi⟩ := t
    cases ps' with
    | nil => simp at hl
    | cons p ps' =>
    have hlen : acc.length + (ps'.length + 1) = ps.length := by
      have := congrArg List.length hdr
      simp at this; omega
    have hdr' : ps.drop (acc ++ [wa]).length = ps' := by
      rw [List.length_append, ← List.drop_drop, hdr]; rfl
    rw [List.nodup_cons] at hn
    have hE' : VEnv Δ R Γ (Env.bind σ ps (acc ++ [wa])) (.fvar p :: xs) (va :: vs) := by
      rw [Env.bind_snoc hdr]
      refine .cons (by simp [Env.arg]) hwa (hE.agree fun x hx' y hy => ?_)
      have : y ≠ p := fun e => hx x hx' y hy (e ▸ List.mem_cons_self)
      simp [Env.set, this]
    have hV' : Vars L (.fvar p :: xs) := by
      intro x hx' y hy
      rcases List.mem_cons.1 hx' with rfl | hx'
      · simp only [LArg.vars, List.mem_singleton] at hy; exact hL y (by simp [hy])
      · exact hV x hx' y hy
    have ht' : TrCode Δ R L (ps'.reverse.map .fvar ++ .fvar p :: xs) b .ret code := by simpa using ht
    cases h with
    | value hfn | const hfn =>
      simp [Model.lams, Model.instantiate, Model.instantiateAt, Expr.getAppFn] at hfn
    | beta ha' hb =>
      cases Eval.det ha ha'
      have hGb := hG _ (.beta hf ha)
      rw [Model.instantiate1_instantiateAt] at hb hGb
      cases ts with
      | nil =>
        cases ps' with
        | cons => simp at hl
        | nil =>
        obtain ⟨w, hw, hr⟩ := hGb.1.code (J := .ret) rfl hb hE' hV' (by simp [Cont.vars])
          (by simpa [Model.lams] using ht')
        exact ⟨w, .cloCall (by simpa using hlen) (hr _ .ret), hw⟩
      | cons t ts =>
        have hv : VRel Δ R Γ (Model.instantiate (Model.lams (t :: ts) b) (va :: vs)) (.clo σ ps code (acc ++ [wa])) :=
          .clo hE' hdr' (by rintro rfl; simp at hl) (by simpa using hl) hn.2
            (fun x hx' y hy => by
              rcases List.mem_cons.1 hx' with rfl | hx'
              · simp only [LArg.vars, List.mem_singleton] at hy; exact hy ▸ hn.1
              · exact fun h => hx x hx' y hy (List.mem_cons_of_mem _ h))
            hV' (fun y hy => hL y (List.mem_cons_of_mem _ hy)) ht'
        cases Eval.of_value hv.value hb
        refine ⟨_, .cloValue ?_, hv⟩
        simp at hl; omega
  | _, v', .delay (n := n) (w := w) (acc := acc) hv hF hl hw hD, h => by
    have step : ∀ as', ∃ w', as'.length = n →
        Apply1 Γ (w (wa :: as')) wa w' ∧ VRel Δ R Γ v' w' := fun as' => by
      by_cases hn : as'.length = n
      · obtain ⟨w', h'⟩ := VRel.apply hΓ hS hr hf ha hwa hG (hw (wa :: as') (by simp [hn])) h
        exact ⟨w', fun _ => h'⟩
      · exact ⟨.erased, fun h => absurd h hn⟩
    obtain ⟨w', hw'⟩ := Classical.axiomOfChoice step
    cases n with
    | zero =>
      obtain ⟨h₁, h₂⟩ := hw' [] rfl
      exact ⟨_, .cloCall hl (hD [wa] _ hl (.cons h₁ .nil)), h₂⟩
    | succ n =>
      refine ⟨_, .cloValue (by omega), .delay (w := w') ?_ (hF.2 f a _ hr hf (.app hf h))
        (by simp; omega) (fun as' h => (hw' as' h).2) fun as' r hl' hr => ?_⟩
      · exact (hw' (List.replicate (n + 1) .erased) (by simp)).2.value
      · simp only [List.length_append, List.length_singleton] at hl'
        rw [List.append_assoc]
        exact hD (wa :: as') r (by simp; omega) (.cons (hw' as' (by omega)).1 hr)

theorem Apply.arg (hw : VRel Δ R Γ v w) (hf : Eval Δ f v) (h : Apply Δ v a v') :
    ∃ va, Eval Δ a va ∧ Sub Δ a (.app f a) := by
  cases h with
  | beta ha => exact ⟨_, ha, .argLam hf⟩
  | erased ha => exact ⟨_, ha, .argErased hf⟩
  | value hfn hd ha | const hfn hd ha =>
    have hs := (hw.callable hfn hd).strictAt (i := (Model.getAppArgs v).length)
    have := Sub.argStrict (a := a) hf hfn hd hs
    rw [hs] at ha
    cases ha with | strict ha => exact ⟨_, ha, this⟩

theorem TrAlts.length (h : TrAlts Δ R L xs J alts ks minors) : minors.length = ks.length := by
  induction ks generalizing alts minors with
  | nil => cases h; rfl
  | cons k ks ih => cases h with | cons _ _ _ h => simp [ih h]

theorem TrAlts.get {g : Expr → Expr} (h : TrAlts Δ R L xs J alts ks minors) {j : Nat}
    (hj : (ks.map Prod.fst).idxOf? k = some j) (hnf : (ks.map Prod.snd)[j]? = some nf)
    (hm : (minors.map g)[j]? = some m) :
    ∃ ps c minor, altFor k alts = some (ps, c) ∧ m = g minor ∧ (k, nf) ∈ ks ∧ ps.length = nf ∧
      Fresh L ps ∧ TrMinor Δ R (ps ++ L) xs J minor (ps.map .fvar) c := by
  induction ks generalizing alts minors j with
  | nil => simp at hnf
  | cons kn ks ih =>
    cases h with
    | cons hl hf ht h =>
      rename_i ps nf' _ _ _ _ k' _
      by_cases hk : k' = k
      · subst hk
        simp [List.idxOf?_cons] at hj
        subst hj
        simp at hnf hm
        exact ⟨_, _, _, by simp [altFor, ids], hm.symm, by simp [hnf], hl.trans hnf, hf, ht⟩
      · have hk' : (k' == k) = false := by simpa using hk
        simp only [List.map_cons, List.idxOf?_cons, hk', Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hj
        obtain ⟨j, hj, rfl⟩ := hj
        obtain ⟨ps, c, minor, h₁, h₂, h₃, h₄⟩ := ih h (by simpa using hj) (by simpa using hnf) (by simpa using hm)
        exact ⟨ps, c, minor, by simp [altFor, Ne.symm hk, h₁], h₂, List.mem_cons_of_mem _ h₃, h₄⟩

theorem VRel.ctor_inv {ls : List Level} (h : VRel Δ R Γ v w) (hfn : v.getAppFn = .const k ls)
    (hd : Δ k = some (.ctor np nf)) (hn : (Model.getAppArgs v).length = np + nf) :
    ∃ ws, w = .const k ws ∧ VRels Δ R Γ (Model.getAppArgs v) ws ∧ R (.const k ls) := by
  cases h with
  | erased => simp at hfn
  | nat | str => simp [Expr.getAppFn] at hfn
  | const _ hfn' _ _ hRc hws => rw [hfn] at hfn'; cases hfn'; exact ⟨_, rfl, hws, hRc⟩
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => simp [Model.lams, Model.instantiate, Model.instantiateAt, Expr.getAppFn] at hfn
  | delay _ hF =>
    cases hF.1 with
    | lam => simp [Expr.getAppFn] at hfn
    | const hfn' hd' hlt =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'; have := hlt _ _ rfl; omega

theorem VRel.erased_inv (h : VRel Δ R Γ v w) (hv : v = ◾) : w = .erased := by
  cases h with
  | erased => rfl
  | nat | str => cases hv
  | const _ hfn => subst hv; simp at hfn
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => cases hv
  | delay _ hF => subst hv; cases hF.1 with | const hfn => simp at hfn

theorem VRel.nat_inv (h : VRel Δ R Γ v w) (hv : v = .lit (.natVal m)) : w = .lit (.nat m) := by
  cases h with
  | erased | str => cases hv
  | nat => cases hv; rfl
  | const _ hfn => subst hv; simp [Expr.getAppFn] at hfn
  | clo _ _ hp hl =>
    rename_i ts _ _ _ _ _ _ _
    cases ts with
    | nil => exact absurd (List.eq_nil_of_length_eq_zero hl.symm) hp
    | cons t ts => cases hv
  | delay _ hF => subst hv; cases hF.1 with | const hfn => simp [Expr.getAppFn] at hfn

theorem select_sim (hΓ : ΔRel Δ R Γ) (hd : Δ c = some (.cases np ni ks)) {pre : List Expr}
    {ls : List Level} (hp : pre.length = np + 1 + ni) (hw : VRel Δ R Γ vm w)
    (h : Iota (.cases np ni ks) (Model.mkAppN (.const c ls) (pre ++ vm :: minors.map g)) x)
    (ht : TrAlts Δ R L xs J alts ks minors) :
    ∃ ps ws code us minor, Select Γ w alts ps ws code ∧ x = Model.mkAppN (g minor) us ∧
      VRels Δ R Γ us ws ∧ ps.length = us.length ∧ Fresh L ps ∧
      TrMinor Δ R (ps ++ L) xs J minor (ps.map .fvar) code := by
  have hargs : ∀ {as}, Model.getAppArgs (Model.mkAppN (.const c ls) as) = as := by
    simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
  have hmaj : (pre ++ vm :: minors.map g)[np + 1 + ni]? = some vm := by
    rw [List.getElem?_append_right (by omega)]; simp [hp]
  have hmin : ∀ j, (pre ++ vm :: minors.map g)[np + 2 + ni + j]? = (minors.map g)[j]? := by
    intro j
    rw [List.getElem?_append_right (by omega), show np + 2 + ni + j - pre.length = j + 1 by omega]
    rfl
  cases h with
  | ctor hn hm hk hj hnf hsat hx =>
    rw [hargs, hmaj] at hm; cases hm
    rw [hargs, hmin] at hx
    obtain ⟨ps, code, minor, h₁, rfl, h₃, h₄, h₅, h₆⟩ := ht.get hj hnf hx
    obtain ⟨d, hk', hv⟩ := Value.valueAt hw.value hk
    rw [hsat] at hv
    cases hΓ.alts hd h₃ hk' hv
    obtain ⟨ws, rfl, hws, hRc⟩ := hw.ctor_inv hk hk' hsat
    obtain ⟨d', hd', hr⟩ := hΓ.decl hk' .ctor hRc
    cases hr
    exact ⟨ps, _, code, _, minor, .ctor hd' h₁, rfl, hws.drop, by simp [hsat, h₄], h₅, h₆⟩
  | erased hn hm hk hx =>
    rw [hargs, hmaj] at hm; cases hm
    rw [hargs] at hx
    have hx := (hmin 0).symm.trans hx
    subst hk
    cases ht with
    | cons hl hf ht h =>
      cases h
      cases hx
      cases hw.erased_inv rfl
      refine ⟨_, _, _, _, _, .erased rfl, rfl, ?_, by simpa [ids] using hl, hf, ht⟩
      have : (ids _).length = _ := hl
      simp only [ids, List.length_map, Array.length_toList] at this
      rw [this]
      exact .replicate
  | lit hn hm hk hx =>
    rename_i m minor
    rw [hargs, hmaj] at hm; cases hm
    rw [hargs, hmin] at hx
    cases hw.nat_inv rfl
    cases hΓ.nat hd hk
    cases m with
    | zero =>
      obtain ⟨ps, code, minor, h₁, rfl, h₃, h₄, h₅, h₆⟩ :=
        ht.get (k := ``Nat.zero) (j := 0) (nf := 0) (by decide) rfl hx
      cases List.eq_nil_of_length_eq_zero h₄
      exact ⟨[], [], code, [], minor, .zero h₁, rfl, .nil, rfl, h₅, h₆⟩
    | succ m =>
      obtain ⟨ps, code, minor, h₁, rfl, h₃, h₄, h₅, h₆⟩ :=
        ht.get (k := ``Nat.succ) (j := 1) (nf := 1) (by decide) rfl hx
      exact ⟨ps, _, code, [_], minor, .succ h₁, rfl, .cons .nat .nil, h₄, h₅, h₆⟩

theorem TrMinor.sim (h : TrMinor Δ R L xs J m as c) (hE : VEnv Δ R Γ σ xs vs) (hV : Vars L xs)
    (hEa : VEnv Δ R Γ σ as us) (hVa : Vars L as) (hJ : ∀ y ∈ J.vars, y ∈ L)
    (hv : ∀ u ∈ us, Value Δ u) (hx : Eval Δ (Model.mkAppN (Model.instantiate m vs) us) v)
    (hG : Good Δ (Sim Δ R Γ) (Model.mkAppN (Model.instantiate m vs) us)) :
    CodeSim Δ R Γ σ J c v := by
  have hE' := hEa.reverse.append hE
  have hV' := hVa.reverse.append hV
  have hl := hEa.length
  cases h with
  | lam hts ht =>
    rename_i b ts
    obtain ⟨ts', hts', e⟩ := Model.instantiateAt_lams (vs := vs) (k := 0) (ts := ts) (b := b)
    rw [Model.instantiate, e] at hx hG
    obtain ⟨hx, hG'⟩ := Eval.lams_beta (P := Sim Δ R Γ) (by omega) hv hx
    have e' := Model.instantiateAt_append (us := us.reverse) (vs := vs) (k := 0) (e := b)
    rw [List.length_reverse, show us.length = ts.length by omega] at e'
    have hG := hG' hG
    rw [Model.instantiate, e'] at hx hG
    exact hG.1.code rfl hx hE' hV' hJ ht
  | eta ht =>
    rw [hl] at ht
    exact hG.1.code instantiate_eta.symm hx hE' hV' hJ ht

section Main

set_option linter.unusedSectionVars false

variable (hΓ : ΔRel Δ R Γ) (hS : ∀ {y e}, R e → Sub Δ y e → R y) {E : Expr} (hR : R E) (hB : ∀ y, Sub Δ y E → Good Δ (Sim Δ R Γ) y)
include hΓ hS hR hB

mutual
theorem TrArg.sim : ∀ {L xs σ e vs x k c v}, TrArg Δ R L xs e x k c → E = Model.instantiate e vs →
    Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → ArgSim Δ R Γ L σ x k c v
  | _, _, _, _, _, _, _, _, _, .bvar hi, he, h, hE, _ => by
    obtain ⟨u, w, hu, hx, hw⟩ := hE.lookup hi
    simp [Model.instantiate, Model.instantiateAt, hu, Model.liftLooseBVars_zero] at he
    subst he
    cases Eval.of_value hw.value h
    exact ⟨_, w, fun _ _ => rfl, hx, hw, fun _ h => h⟩
  | _, _, _, _, _, _, _, _, _, .erased, he, h, _, _
  | _, _, _, _, _, _, _, _, _, .type, he, h, _, _ => by
    subst he
    cases Eval.of_value .erased h
    exact ⟨_, _, fun _ _ => rfl, rfl, .erased, fun _ h => h⟩
  | _, _, _, _, _, _, _, _, _, .erasedVar hx, he, h, _, _ => by
    subst he
    cases Eval.of_value .erased h
    exact ⟨_, _, .set hx, Env.set_self, .erased, fun _ h => .let .erased h⟩
  | _, _, _, _, _, _, _, _, _, .nat hx, he, h, _, _ => by
    subst he
    cases Eval.of_value .lit h
    exact ⟨_, _, .set hx, Env.set_self, .nat, fun _ h => .let .lit h⟩
  | _, _, _, _, _, _, _, _, _, .str hx, he, h, _, _ => by
    subst he
    cases Eval.of_value .lit h
    exact ⟨_, _, .set hx, Env.set_self, .str, fun _ h => .let .lit h⟩
  | _, _, _, _, _, _, _, _, _, .app hx ht, he, h, hE, hV => by
    obtain ⟨σ', w₀, ws, w, hA, hh, hs, ha, hw, hr⟩ := ht.sim he h hE hV
    exact ⟨_, w, fun y hy => (Agree.set hx y hy).trans (hA y hy), Env.set_self, hw,
      fun r h => hr r (.let (hh.eval hs ha) h)⟩
  | _, _, _, _, _, _, _, _, _, .proj hx ht, he, h, hE, hV => by
    subst he
    have hG := hB _ .proj
    cases h with
    | projErased h =>
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := hG.1.arg rfl h hE hV ht
      cases hw.erased_inv rfl
      exact ⟨_, _, fun y hy => (Agree.set hx y hy).trans (hA y hy), Env.set_self, .erased,
        fun r h => hr r (.let (.projErased hy) h)⟩
    | proj h hfn hd hn hi =>
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := hG.1.arg rfl h hE hV ht
      obtain ⟨ws, rfl, hws, hRc⟩ := hw.ctor_inv hfn hd hn
      obtain ⟨u, hu, hv⟩ := hws.get hi
      obtain ⟨d', hd', hr'⟩ := hΓ.decl hd .ctor hRc
      cases hr'
      exact ⟨_, _, fun y hy => (Agree.set hx y hy).trans (hA y hy), Env.set_self, hv,
        fun r h => hr r (.let (.proj hy hd' (hws.length ▸ hn) hu) h)⟩
  | _, _, _, _, _, _, _, _, _, .lam (ts := ts) hx hf hl hts ht, he, h, hE, hV => by
    have hv : VRel Δ R Γ (Model.instantiate (Model.lams ts _) _) (.clo _ (ids _) _ []) :=
      .clo (by rw [Env.bind_nil]; exact hE) rfl
        (fun h => hts (List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length h; simp [ids] at this; simp [hl, this])))
        (by simp [ids, hl]) hf.1 (fun x hx y hy hp => hf.2 y hp (hV x hx y hy)) hV.mono
        (fun y hy => List.mem_append_left _ hy) ht
    subst he
    cases Eval.of_value hv.value h
    exact ⟨_, _, .set hx, Env.set_self, hv, fun _ h => .fun h⟩
  | _, _, _, _, _, _, _, _, _, .letE hv hb, he, h, hE, hV => by
    subst he
    cases h with
    | letE h₁ h₂ =>
      have hG := hB _ (.letB h₁)
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := (hB _ .letV).1.arg rfl h₁ hE hV hv
      rw [Model.instantiate1_instantiateAt] at h₂ hG
      obtain ⟨σ'', w', hA', hy', hw', hr'⟩ := hG.1.arg rfl h₂ (.cons hy hw (hA.venv hE hV))
        (fun x hx z hz => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_append_left _ hz
          · exact hV.mono x hx z hz) hb
      exact ⟨σ'', w', hA.trans hA', hy', hw', fun r h => hr r (hr' r h)⟩
  | _, _, _, _, _, _, _, _, _, .mdata ht, he, h, hE, hV => by
    subst he
    cases h with
    | mdata h => exact (hB _ .mdata).1.arg rfl h hE hV ht
  | _, _, σ, _, vs, _, _, _, v, .casesFun (ps := ps) (cb := cb) hx hf hne hF ht, he, h, hE, hV => by
    have step : ∀ as : List LVal, ∃ w, as.length = (ids ps).length →
        VRel Δ R Γ v w ∧ ∀ r, ApplyL Γ w as r → EvalC Γ (Env.bind σ (ids ps) as) cb r := fun as => by
      by_cases hl : as.length = (ids ps).length
      · obtain ⟨w, hw, hr⟩ := ht.sim (σ := Env.bind σ (ids ps) as) he h
          (Agree.venv (.bind hf) hE hV) hV.mono (fun y hy => List.mem_append_left _ hy)
        exact ⟨w, fun _ => ⟨hw, fun r h => hr r (.app (Env.map_bind hf.1 hl.symm) h)⟩⟩
      · exact ⟨.erased, fun h => absurd h hl⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice step
    obtain ⟨n, hn⟩ : ∃ n, (ids ps).length = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => hne (List.eq_nil_of_length_eq_zero h)
    refine ⟨_, .clo σ (ids ps) cb [], .set hx, Env.set_self,
      .delay (n := n) (w := w) (Contextual.Eval.value h) (hn ▸ hF vs v (he ▸ hR) (he ▸ h)) (by simp [hn])
        (fun as hl => (hw as (hl.trans hn.symm)).1) (fun as r hl ha => ?_), fun _ h => .fun h⟩
    exact (hw as (by simpa using hl)).2 r ha
  | _, _, σ, _, _, _, k, _, _, .casesJp (y := y) hy hj ht, he, h, hE, hV => by
    obtain ⟨w, hw, hr⟩ := ht.sim (σ := Env.set σ _ (.clo σ [y] k [])) he h
      (Agree.venv (.set hj) hE hV) (Vars.mono (L' := [_]) hV) (by simp [Cont.vars])
    exact ⟨Env.set σ y w, w, .set hy, Env.set_self, hw,
      fun r h => .jp (hr r (.jmp Env.set_self h))⟩
  | _, _, _, _, vs, _, _, _, v, .unreach hU, he, h, _, _ => absurd (he ▸ h) (hU vs v (he ▸ hR))

theorem TrFn.sim : ∀ {L xs σ e vs hd as k c v}, TrFn Δ R L xs e hd as k c →
    E = Model.instantiate e vs → Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs →
    FnSim Δ R Γ L σ hd as k c v
  | _, _, σ, _, _, _, _, _, _, v, .const (c := c) (us := us) hd hc, he, h, _, _ => by
    subst he
    have key : ∃ w, Start Γ c w ∧ VRel Δ R Γ v w := by
      cases h with
      | constErased hd' => rw [hd] at hd'; cases hd'; cases hc
      | constValue hd' hv =>
        rw [hd] at hd'; cases hd'
        obtain ⟨d', hΓd, hr⟩ := hΓ.decl hd hc hR
        exact ⟨_, .value hΓd (by rw [hr.valueAt]; exact hv), .const (.const hd hv) rfl hd hc hR .nil⟩
      | const hd' h =>
        rw [hd] at hd'; cases hd'
        obtain ⟨d', w, hΓd, hw, hv⟩ := Call.sim hΓ hd hc hR
          (fun x hx => hS hR (.const hd (.inl hx))) (ws := []) .nil h
          fun x hx => hB _ (.const hd (.inl hx))
        exact ⟨w, .call hΓd hw, hv⟩
    obtain ⟨w, hs, hw⟩ := key
    exact ⟨σ, w, [], w, fun _ _ => rfl, .const hs, rfl, .nil, hw, fun _ h => h⟩
  | _, _, _, _, _, _, _, _, _, _, .fvar ht, he, h, hE, hV => by
    obtain ⟨σ', w, hA, hy, hw, hr⟩ := ht.sim he h hE hV
    exact ⟨σ', w, [], w, hA, .fvar hy, rfl, .nil, hw, hr⟩
  | _, _, _, _, _, _, _, _, _, _, .app hf ha, he, h, hE, hV => by
    subst he
    cases h with
    | app h₁ h₂ =>
      obtain ⟨σ', w₀, ws, w, hA, hh, hs, hap, hw, hr⟩ := (hB _ .fn).1.fn rfl h₁ hE hV hf
      obtain ⟨va, hva, hsub⟩ := Apply.arg hw h₁ h₂
      obtain ⟨σ'', wa, hA', hx, hwa, hr'⟩ := (hB _ hsub).1.arg rfl hva (hA.venv hE hV) hV.mono ha
      obtain ⟨w', hw', hv⟩ := VRel.apply hΓ hS hR h₁ hva hwa hB hw h₂
      refine ⟨σ'', w₀, ws ++ [wa], w', hA.trans hA',
        hh.agree fun y hy => hA' y (by simp [hy]), Env.mapM_snoc ?_ hx, hap.snoc hw', hv,
        fun r h => hr r (hr' r h)⟩
      rw [Env.mapM_agree fun x hx y hy => hA' y ?_, hs]
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨x, hx, hy⟩)

theorem TrCode.sim : ∀ {L xs σ e vs J c v}, TrCode Δ R L xs e J c → E = Model.instantiate e vs →
    Eval Δ E v → VEnv Δ R Γ σ xs vs → Vars L xs → (∀ y ∈ J.vars, y ∈ L) → CodeSim Δ R Γ σ J c v
  | _, _, _, _, _, _, _, _, .deliver ht hd, he, h, hE, hV, hJ => by
    obtain ⟨σ', w, hA, hx, hw, hr⟩ := ht.sim he h hE hV
    refine ⟨w, hw, fun r hJr => hr r ?_⟩
    have hJr := hJr.agree fun y hy => hA y (hJ y hy)
    cases hd with
    | ret => cases hJr; exact .return hx
    | jmp => cases hJr with | jmp hj h => exact .jmp (ws := [w]) hj (by simp [hx]) rfl h
    | app =>
      cases hJr with
      | app hy h =>
        exact .let (.fvar hx (by simpa using Env.mapM_fvars hy) h) (.return Env.set_self)
  | _, _, _, _, _, _, _, _, .letE hv hb, he, h, hE, hV, hJ => by
    subst he
    cases h with
    | letE h₁ h₂ =>
      have hG := hB _ (.letB h₁)
      obtain ⟨σ', w, hA, hy, hw, hr⟩ := (hB _ .letV).1.arg rfl h₁ hE hV hv
      rw [Model.instantiate1_instantiateAt] at h₂ hG
      obtain ⟨w', hw', hr'⟩ := hG.1.code rfl h₂ (.cons hy hw (hA.venv hE hV))
        (fun x hx z hz => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_append_left _ hz
          · exact hV.mono x hx z hz) (fun y hy => List.mem_append_right _ (hJ y hy)) hb
      exact ⟨w', hw', fun r h => hr r (hr' r (h.agree fun y hy => hA y (hJ y hy)))⟩
  | _, _, _, _, _, _, _, _, .mdata ht, he, h, hE, hV, hJ => by
    subst he
    cases h with
    | mdata h => exact (hB _ .mdata).1.code rfl h hE hV hJ ht
  | _, _, _, _, vs, _, _, _, .cases (minors := minors) (pre := pre) (major := major) hd hp hm ha, he, h, hE, hV, hJ => by
    rw [Model.instantiate_mkAppN, List.map_append, List.map_cons] at he
    subst he
    obtain ⟨vm, hvm, hs, hr⟩ := Eval.cases_inv hd (by simpa using hp) (by simp [ha.length]) h
    rcases hr with ⟨hl, _⟩ | ⟨x, hi, hx, hsx⟩
    · simp [ha.length] at hl
    · obtain ⟨σ', w, hA, hxw, hw, hr⟩ := (Good.trans hB hs).1.arg rfl hvm hE hV hm
      obtain ⟨ps, ws, code, us, minor, hsel, rfl, hus, hl, hf, ht⟩ :=
        select_sim hΓ hd (by simpa using hp) hw hi ha
      have hA' := hA.trans (L' := []) (Agree.bind (ws := ws) hf)
      obtain ⟨w', hw', hr'⟩ := ht.sim (σ := Env.bind σ' ps ws) (hA'.venv hE hV) hV.mono
        (.ofBind hf.1 hl hus) .fvars (fun y hy => List.mem_append_right _ (hJ y hy)) hus.value hx
        (hB _ hsx)
      exact ⟨w', hw', fun r h =>
        hr r (.cases hxw hsel (hr' r (h.agree fun y hy => hA' y (hJ y hy))))⟩
  | _, _, _, _, vs, _, _, _, .casesErased (np := np) (ni := ni) (nf := nf) (minor := minor) (pre := pre) hd hp ht, he, h, hE, hV, hJ => by
    rw [Model.instantiate_mkAppN, List.map_append] at he
    subst he
    obtain ⟨vm, hvm, _, hr⟩ := Eval.cases_inv (major := ◾) (ms := [Model.instantiate minor vs]) hd
      (by simpa using hp) (by simp) h
    cases Eval.of_value .erased hvm
    rcases hr with ⟨hl, _⟩ | ⟨x, hi, hx, hsx⟩
    · simp at hl
    · have hG := hB _ hsx
      have : x = Model.mkAppN (Model.instantiate minor vs) (List.replicate nf ◾) := by
        refine hi.det (.erased ?_ ?_ rfl ?_)
        all_goals simp [Model.getAppArgs_mkAppN, Model.getAppArgs, hp]
        · rw [List.getElem?_append_right (by simp; omega)]
          simp [hp, show np + 2 + ni - (np + 1 + ni) = 1 by omega]
      subst this
      exact ht.sim hE hV .erased (fun x hx y hy => by
        rw [List.eq_of_mem_replicate hx] at hy; simp [LArg.vars] at hy) hJ
        (fun u hu => by rw [List.eq_of_mem_replicate hu]; exact .erased) hx hG
  | _, _, _, _, vs, _, _, v, .unreach hU, he, h, _, _, _ => absurd (he ▸ h) (hU vs v (he ▸ hR))
end

end Main

theorem Good.of_acc (hΓ : ΔRel Δ R Γ) (hS : ∀ {y e}, R e → Sub Δ y e → R y) (h : Acc (Sub Δ) E)
    (hR : R E) : Good Δ (Sim Δ R Γ) E := by
  induction h with
  | intro E _ ih =>
    have ih := fun y hy => ih y hy (hS hR hy)
    exact ⟨⟨fun he h hE hV ht => ht.sim hΓ hS hR ih he h hE hV,
      fun he h hE hV ht => ht.sim hΓ hS hR ih he h hE hV,
      fun he h hE hV hJ ht => ht.sim hΓ hS hR ih he h hE hV hJ⟩, fun _ hy => (Good.trans ih hy).1⟩

theorem Eval.lower (hS : ∀ {y e}, R e → Sub Δ y e → R y) (hΓ : ΔRel Δ R Γ) (hR : R e)
    (h : Eval Δ e v) (ht : TrCode Δ R [] [] e .ret c) :
    ∃ w, EvalC Γ (fun _ => none) c w ∧ VRel Δ R Γ v w := by
  obtain ⟨w, hw, hr⟩ := (Good.of_acc hΓ hS h.acc hR).1.code (vs := [])
    Model.instantiateAt_nil.symm h .nil
    (by intro x hx; cases hx) (by intro y hy; cases hy) ht
  exact ⟨w, hr w .ret, hw⟩

theorem Eval.lower_nat (hS : ∀ {y e}, R e → Sub Δ y e → R y) (hΓ : ΔRel Δ R Γ) (hR : R e)
    (h : Eval Δ e (.lit (.natVal n))) (ht : TrCode Δ R [] [] e .ret c) :
    EvalC Γ (fun _ => none) c (.lit (.nat n)) := by
  obtain ⟨w, hr, hw⟩ := Eval.lower hS hΓ hR h ht
  cases hw.nat_inv rfl
  exact hr

end OpSem.LCNF
