import OpSem.Syntax.Closed
import OpSem.BigStep.Cost
import OpSem.BigStep.Closed
import OpSem.Contextual.Equiv
open Lean Relation OpSem.Contextual

namespace OpSem

variable (Δ : Name → Option CDecl)

/-- `Sub Δ y e`: the evaluation of `e` evaluates `y`. -/
inductive Sub : Expr → Expr → Prop
  | mdata : Sub e (.mdata m e)
  | letV : Sub e (.letE n t e b nd)
  | letB : Eval Δ e ve → Sub (Model.instantiate1 b ve) (.letE n t e b nd)
  | const : Δ c = some d → Delta d (.const c us) x ∨ Iota d (.const c us) x → Sub x (.const c us)
  | fn : Sub f (.app f a)
  | argLam : Eval Δ f (.lam n t b bi) → Sub a (.app f a)
  | argErased : Eval Δ f ◾ → Sub a (.app f a)
  | argStrict : Eval Δ f vf → vf.getAppFn = .const c us → Δ c = some d →
      d.strictAt (Model.getAppArgs vf).length = true → Sub a (.app f a)
  | beta : Eval Δ f (.lam n t b bi) → Eval Δ a va → Sub (Model.instantiate1 b va) (.app f a)
  | red : Eval Δ f vf → vf.getAppFn = .const c us → Δ c = some d →
      Arg Δ (d.strictAt (Model.getAppArgs vf).length) a a' →
      Delta d (.app vf a') x ∨ Iota d (.app vf a') x → Sub x (.app f a)
  | proj : Sub s (.proj S i s)

variable {Δ}

theorem Arg.det (h₁ : Arg Δ s a v) (h₂ : Arg Δ s a w) : v = w := by
  cases h₁ with
  | strict h₁ => cases h₂ with | strict h₂ => exact Eval.det h₁ h₂
  | lazy => cases h₂; rfl

theorem Delta.det (h₁ : Delta d e x) (h₂ : Delta d e y) : x = y :=
  Option.some.inj (h₁.delta_eq.symm.trans h₂.delta_eq)

theorem Iota.det (h₁ : Iota d e x) (h₂ : Iota d e y) : x = y :=
  Option.some.inj (h₁.iota_eq.symm.trans h₂.iota_eq)

theorem Red.det (h₁ : Delta d e x ∨ Iota d e x) (h₂ : Delta d e y ∨ Iota d e y) : x = y := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact h₁.det h₂
  · cases h₁ <;> cases h₂
  · cases h₁ <;> cases h₂
  · exact h₁.det h₂

mutual
theorem Eval.acc : ∀ {e v}, Eval Δ e v → Acc (Sub Δ) e
  | _, _, .erased | _, _, .lit | _, _, .sort | _, _, .forallE | _, _, .lam => ⟨_, nofun⟩
  | _, _, .mdata h => ⟨_, fun _ hy => by cases hy; exact h.acc⟩
  | _, _, .letE h hb => ⟨_, fun _ hy => by
      cases hy with
      | letV => exact h.acc
      | letB h' => have hb := hb.acc; cases Eval.det h h'; exact hb⟩
  | _, _, .constErased hd => ⟨_, fun _ hy => by
      cases hy with
      | const hd' hr => rw [hd] at hd'; cases hd'; rcases hr with hr | hr <;> cases hr⟩
  | _, _, .constValue hd hv => ⟨_, fun _ hy => by
      cases hy with
      | const hd' hr =>
        rw [hd] at hd'; cases hd'
        rcases hr with hr | hr
        · have := hr.valueAt; simp [Model.getAppArgs, hv] at this
        · have := hr.valueAt; simp [Model.getAppArgs, hv] at this⟩
  | _, _, .const hd hc => ⟨_, fun _ hy => by
      have hcA := fun {x} => hc.acc (x := x)
      cases hy with
      | const hd' hr => rw [hd] at hd'; cases hd'; exact hcA hr⟩
  | _, _, .app hf ha => ha.acc hf hf.acc
  | _, _, .projErased h => ⟨_, fun _ hy => by cases hy; exact h.acc⟩
  | _, _, .proj h _ _ _ _ => ⟨_, fun _ hy => by cases hy; exact h.acc⟩

theorem Apply.acc : ∀ {vf a v f}, Apply Δ vf a v → Eval Δ f vf → Acc (Sub Δ) f →
    Acc (Sub Δ) (.app f a)
  | _, _, _, _, .beta ha hb, hf, hacc => ⟨_, fun _ hy => by
      cases hy with
      | fn => exact hacc
      | argLam | argErased | argStrict => exact ha.acc
      | beta hf' ha' => have hb := hb.acc; cases Eval.det hf hf'; cases Eval.det ha ha'; exact hb
      | red hf' hfn => cases Eval.det hf hf'; simp [Expr.getAppFn] at hfn⟩
  | _, _, _, _, .erased ha, hf, hacc => ⟨_, fun _ hy => by
      cases hy with
      | fn => exact hacc
      | argLam | argErased | argStrict => exact ha.acc
      | beta hf' ha' => cases Eval.det hf hf'
      | red hf' hfn => cases Eval.det hf hf'; simp at hfn⟩
  | _, _, _, _, .value hfn hd ha hv, hf, hacc => ⟨_, fun _ hy => by
      have haA := ha.acc
      cases hy with
      | fn => exact hacc
      | argLam hf' => cases Eval.det hf hf'; simp [Expr.getAppFn] at hfn
      | argErased hf' => cases Eval.det hf hf'; simp at hfn
      | argStrict hf' hfn' hd' hs =>
        cases Eval.det hf hf'; rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
        exact haA hs
      | beta hf' ha' => cases Eval.det hf hf'; simp [Expr.getAppFn] at hfn
      | red hf' hfn' hd' ha' hr =>
        cases Eval.det hf hf'; rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
        rcases hr with hr | hr
        · have := hr.valueAt; simp [Model.getAppArgs, hv] at this
        · have := hr.valueAt; simp [Model.getAppArgs, hv] at this⟩
  | _, _, _, _, .const hfn hd ha hc, hf, hacc => ⟨_, fun _ hy => by
      have haA := ha.acc
      have hcA := fun {x} => hc.acc (x := x)
      cases hy with
      | fn => exact hacc
      | argLam hf' => cases Eval.det hf hf'; simp [Expr.getAppFn] at hfn
      | argErased hf' => cases Eval.det hf hf'; simp at hfn
      | argStrict hf' hfn' hd' hs =>
        cases Eval.det hf hf'; rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
        exact haA hs
      | beta hf' ha' => cases Eval.det hf hf'; simp [Expr.getAppFn] at hfn
      | red hf' hfn' hd' ha' hr =>
        cases Eval.det hf hf'; rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
        cases Arg.det ha ha'
        exact hcA hr⟩

theorem Arg.acc : ∀ {s a a'}, Arg Δ s a a' → s = true → Acc (Sub Δ) a
  | _, _, _, .strict h, _ => h.acc

theorem Call.acc : ∀ {d e v x}, Call Δ d e v → Delta d e x ∨ Iota d e x → Acc (Sub Δ) x
  | _, _, _, _, .delta h hx, hr => by have hx := hx.acc; cases Red.det (.inl h) hr; exact hx
  | _, _, _, _, .iota h hx, hr => by have hx := hx.acc; cases Red.det (.inr h) hr; exact hx
end

variable {P R : Expr → Prop}

/-- `P` holds of `e` and of each expression that the evaluation of `e` evaluates. -/
def Good (Δ : Name → Option CDecl) (P : Expr → Prop) (e : Expr) : Prop :=
  P e ∧ ∀ y, TransGen (Sub Δ) y e → P y

theorem Good.sub (h : Good Δ P e) (hs : Sub Δ y e) : Good Δ P y :=
  ⟨h.2 _ (.single hs), fun _ hz => h.2 _ (.tail hz hs)⟩

theorem Good.trans (h : ∀ y, Sub Δ y e → Good Δ P y) (hs : TransGen (Sub Δ) z e) :
    Good Δ P z := by
  cases hs with
  | single hs => exact h _ hs
  | tail hz hs => exact ⟨(h _ hs).2 _ hz, fun _ hy => (h _ hs).2 _ (hy.trans hz)⟩

theorem Eval.lams_beta (hl : ts.length = us.length) (hv : ∀ u ∈ us, Value Δ u)
    (h : Eval Δ (Model.mkAppN (Model.lams ts b) us) v) :
    Eval Δ (Model.instantiate b us.reverse) v ∧
      (Good Δ P (Model.mkAppN (Model.lams ts b) us) → Good Δ P (Model.instantiate b us.reverse)) := by
  induction us using list_snoc_induction generalizing ts b v with
  | nil =>
    cases List.eq_nil_of_length_eq_zero hl
    simpa [Model.lams, Model.mkAppN, Model.instantiate, Model.instantiateAt_nil] using h
  | snoc us u ih =>
    rcases List.eq_nil_or_concat ts with rfl | ⟨ts, ⟨n, t, bi⟩, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at hl h ⊢
      rw [Model.mkAppN_snoc] at h ⊢
      rw [Model.lams_snoc] at h ⊢
      cases h with
      | app hf ha =>
        obtain ⟨hf', _⟩ := ih (by simpa using hl) (fun w hw => hv w (by simp [hw])) hf
        have hu : Value Δ u := hv u (by simp)
        cases hf' with
        | lam =>
          cases ha with
          | beta ha hb =>
            cases Eval.of_value hu ha
            have hs := Sub.beta hf ha
            rw [Model.instantiate1_instantiateAt] at hb hs
            exact ⟨by simpa using hb, fun hG => by simpa using hG.sub hs⟩
          | value hfn | const hfn => simp [Expr.getAppFn] at hfn

/-- `R` holds of each expression that a run evaluates, and of the results. -/
structure Run (Δ : Name → Option CDecl) (R : Expr → Prop) : Prop where
  sub : R e → Sub Δ y e → R y
  value : R e → Eval Δ e v → R v

theorem Run.trans (hR : Run Δ R) (h : R e) (hs : TransGen (Sub Δ) y e) : R y := by
  induction hs with
  | single hs => exact hR.sub h hs
  | tail _ hs ih => exact ih (hR.sub h hs)

theorem Run.good (hR : Run Δ R) (h : R e) : Good Δ R e := ⟨h, fun _ => hR.trans h⟩

/-- `Reach Δ e y`: the run of `e` evaluates `y`, or `y` is a result in that run. -/
inductive Reach (Δ : Name → Option CDecl) (e : Expr) : Expr → Prop
  | refl : Reach Δ e e
  | sub : Reach Δ e x → Sub Δ y x → Reach Δ e y
  | value : Reach Δ e x → Eval Δ x v → Reach Δ e v

theorem Reach.run : Run Δ (Reach Δ e) := ⟨.sub, .value⟩

theorem CallN.sub (h : CallN Δ n d e v) (hr : Delta d e x ∨ Iota d e x) : EvalN Δ n x v := by
  cases h with
  | delta h hx => cases Red.det (.inl h) hr; exact hx
  | iota h hx => cases Red.det (.inr h) hr; exact hx

theorem Sub.evalN (hs : Sub Δ y e) (h : EvalN Δ n e v) : ∃ m w, m < n ∧ EvalN Δ m y w := by
  cases hs with
  | mdata => cases h with | mdata h => exact ⟨_, _, by omega, h⟩
  | letV => cases h with | letE h _ => exact ⟨_, _, by omega, h⟩
  | letB h' => cases h with | letE h h₂ => cases Eval.det h.eval h'; exact ⟨_, _, by omega, h₂⟩
  | proj => cases h with
    | projErased h => exact ⟨_, _, by omega, h⟩
    | proj h => exact ⟨_, _, by omega, h⟩
  | const hd hr => cases h with
    | constErased hd' => rw [hd] at hd'; cases hd'; rcases hr with hr | hr <;> cases hr
    | constValue hd' hv =>
      rw [hd] at hd'; cases hd'
      rcases hr with hr | hr <;> (have := hr.valueAt; simp [Model.getAppArgs, hv] at this)
    | const hd' hc => rw [hd] at hd'; cases hd'; exact ⟨_, _, by omega, hc.sub hr⟩
  | fn => cases h with | app h _ => exact ⟨_, _, by omega, h⟩
  | argLam hf => cases h with
    | app h h' =>
      cases Eval.det h.eval hf
      cases h' with
      | beta h => exact ⟨_, _, by omega, h⟩
      | value hfn | const hfn => simp [Expr.getAppFn] at hfn
  | argErased hf => cases h with
    | app h h' =>
      cases Eval.det h.eval hf
      cases h' with
      | erased h => exact ⟨_, _, by omega, h⟩
      | value hfn | const hfn => simp at hfn
  | argStrict hf hfn hd hs => cases h with
    | app h h' =>
      cases Eval.det h.eval hf
      cases h' with
      | beta => simp [Expr.getAppFn] at hfn
      | erased => simp at hfn
      | value hfn' hd' ha =>
        rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'; rw [hs] at ha
        cases ha with | strict ha => exact ⟨_, _, by omega, ha⟩
      | const hfn' hd' ha =>
        rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'; rw [hs] at ha
        cases ha with | strict ha => exact ⟨_, _, by omega, ha⟩
  | beta hf ha => cases h with
    | app h h' =>
      cases Eval.det h.eval hf
      cases h' with
      | beta h₁ h₂ => cases Eval.det h₁.eval ha; exact ⟨_, _, by omega, h₂⟩
      | value hfn | const hfn => simp [Expr.getAppFn] at hfn
  | red hf hfn hd ha hr => cases h with
    | app h h' =>
      cases Eval.det h.eval hf
      cases h' with
      | beta => simp [Expr.getAppFn] at hfn
      | erased => simp at hfn
      | value hfn' hd' _ hv =>
        rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
        rcases hr with hr | hr <;> (have := hr.valueAt; simp [Model.getAppArgs, hv] at this)
      | const hfn' hd' ha' hc =>
        rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
        cases Arg.det ha ha'.arg
        exact ⟨_, _, by omega, hc.sub hr⟩

theorem Sub.evalN_trans (hs : TransGen (Sub Δ) y e) (h : EvalN Δ n e v) :
    ∃ m w, m < n ∧ EvalN Δ m y w := by
  induction hs generalizing n v with
  | single hs => exact hs.evalN h
  | tail _ hs ih =>
    obtain ⟨m, w, hm, h⟩ := hs.evalN h
    obtain ⟨k, u, hk, h⟩ := ih h
    exact ⟨k, u, by omega, h⟩

theorem Sub.closed (hC : DClosed Δ) (hs : Sub Δ y e) (hc : Closed 0 e) : Closed 0 y := by
  cases hs with
  | mdata | proj => exact hc
  | letV => exact hc.2.1
  | letB h => exact closed_inst hc.2.2 (Eval.closed hC h hc.2.1)
  | const hd hr => exact red_closed hC hd hc hr
  | fn => exact hc.1
  | argLam | argErased | argStrict => exact hc.2
  | beta hf ha => exact closed_inst (Eval.closed hC hf hc.1).2 (Eval.closed hC ha hc.2)
  | red hf _ hd ha hr => exact red_closed hC hd (e := .app _ _) ⟨Eval.closed hC hf hc.1, Arg.closed hC ha hc.2⟩ hr

theorem Sub.closed_trans (hC : DClosed Δ) (hs : TransGen (Sub Δ) y e) (hc : Closed 0 e) : Closed 0 y := by
  induction hs with
  | single hs => exact hs.closed hC hc
  | tail _ hs ih => exact ih (hs.closed hC hc)

theorem Sub.args (hd : Δ c = some (.defn ps N b)) : ∀ (as : List Expr) {v}, as.length ≤ N →
    Eval Δ (Model.mkAppN (.const c us) as) v →
    ∀ a ∈ as, TransGen (Sub Δ) a (Model.mkAppN (.const c us) as) := by
  intro as
  induction as using list_snoc_induction with
  | nil => intro _ _ _ _ h; cases h
  | snoc as a ih =>
    intro v hl h x hx
    simp at hl
    rw [Model.mkAppN_snoc] at h ⊢
    cases h with
    | app h₁ h₂ =>
      rcases List.mem_append.1 hx with hx | hx
      · exact .trans (ih (by omega) h₁ x hx) (.single .fn)
      · cases List.mem_singleton.1 hx
        obtain ⟨n, h⟩ := EvalN.of h₁
        obtain ⟨ws, rfl, hlen, _⟩ := h.partial hd as (by omega)
        exact .single (.argStrict h₁ getAppFn_mkAppN_const hd rfl)

theorem Sub.unfold {as ws : List Expr} (hd : Δ c = some (.defn ps as.length b)) (hl : ws.length = as.length)
    (h : Eval Δ (Model.mkAppN (.const c us) as) v)
    (hw : ∀ (i : Nat) a w, as[i]? = some a → ws[i]? = some w → Eval Δ a w) :
    Sub Δ (Model.mkAppN (Model.instantiateLevelParams ps us b) ws) (Model.mkAppN (.const c us) as) := by
  rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
  · cases List.eq_nil_of_length_eq_zero hl
    exact .const hd (.inl (.defn rfl))
  · simp only [List.concat_eq_append] at *
    rw [Model.mkAppN_snoc] at h ⊢
    cases h with
    | app h₁ _ =>
      obtain ⟨n, h⟩ := EvalN.of h₁
      obtain ⟨us', rfl, hlen, hargs⟩ := h.partial hd as (by simp)
      obtain ⟨ws, w, rfl⟩ : ∃ ws' w, ws = ws' ++ [w] := by
        rcases List.eq_nil_or_concat ws with rfl | ⟨ws, w, rfl⟩
        · simp at hl
        · exact ⟨ws, w, by simp⟩
      have hl : ws.length = as.length := by simpa using hl
      have e : us' = ws := List.ext_getElem (by omega) fun i h₁ h₂ => by
        obtain ⟨_, _, h⟩ := hargs i as[i] us'[i] (by simp) (by simp)
        refine Eval.det h.eval (hw i as[i] ws[i] ?_ ?_)
        · rw [List.getElem?_append_left (by omega)]; simp
        · rw [List.getElem?_append_left (by omega)]; simp
      subst e
      have ha : Eval Δ a w := hw as.length a w (by simp) (by simp [← hl])
      have := Sub.red (x := Model.mkAppN (Model.instantiateLevelParams ps us b) (us' ++ [w])) h₁
        getAppFn_mkAppN_const hd (a' := w) (.strict ha) (.inl ?_)
      · exact this
      · have := Delta.defn (ps := ps) (n := (as ++ [a]).length) (value := b)
          (e := .app (Model.mkAppN (.const c us) us') w)
          (by simp [Model.getAppArgs, getAppArgs_mkAppN_const, hlen])
        simpa [Model.getAppArgs, getAppArgs_mkAppN_const, Model.getAppLevels,
          Model.getAppLevels_eq getAppFn_mkAppN_const] using this

end OpSem
