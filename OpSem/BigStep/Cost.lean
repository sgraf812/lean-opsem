import OpSem.Contextual.Equiv
import OpSem.Syntax.Closed
open Lean OpSem.Contextual

namespace OpSem

variable {Δ : Name → Option CDecl}

section
variable (Δ : Name → Option CDecl)
mutual
inductive EvalN : Nat → Expr → Expr → Prop
  | erased : EvalN 0 ◾ ◾
  | lit : EvalN 0 (.lit l) (.lit l)
  | sort : EvalN 0 (.sort u) (.sort u)
  | forallE : EvalN 0 (.forallE n t b bi) (.forallE n t b bi)
  | lam : EvalN 0 (.lam n t b bi) (.lam n t b bi)
  | mdata : EvalN i e v → EvalN (i + 1) (.mdata m e) v
  | letE : EvalN i e ve → EvalN j (Model.instantiate1 b ve) v → EvalN (i + j + 1) (.letE n t e b nd) v
  | constErased : Δ c = some .erased → EvalN 0 (.const c us) ◾
  | constValue : Δ c = some d → d.valueAt 0 = true → EvalN 0 (.const c us) (.const c us)
  | const : Δ c = some d → CallN i d (.const c us) v → EvalN (i + 1) (.const c us) v
  | app : EvalN i f vf → ApplyN j vf a v → EvalN (i + j + 1) (.app f a) v
  | projErased : EvalN i s ◾ → EvalN (i + 1) (.proj S k s) ◾
  | proj : EvalN i s vs → vs.getAppFn = .const k us → Δ k = some (.ctor np nf) →
      (Model.getAppArgs vs).length = np + nf → (Model.getAppArgs vs)[np + m]? = some v → EvalN (i + 1) (.proj S m s) v
inductive ApplyN : Nat → Expr → Expr → Expr → Prop
  | beta : EvalN i a va → EvalN j (Model.instantiate1 b va) v → ApplyN (i + j) (.lam n t b bi) a v
  | erased : EvalN i a va → ApplyN i ◾ a ◾
  | value : vf.getAppFn = .const c us → Δ c = some d →
      ArgN i (d.strictAt (Model.getAppArgs vf).length) a a' →
      d.valueAt ((Model.getAppArgs vf).length + 1) = true → ApplyN i vf a (.app vf a')
  | const : vf.getAppFn = .const c us → Δ c = some d →
      ArgN i (d.strictAt (Model.getAppArgs vf).length) a a' → CallN j d (.app vf a') v →
      ApplyN (i + j) vf a v
inductive ArgN : Nat → Bool → Expr → Expr → Prop
  | strict : EvalN i a v → ArgN i true a v
  | lazy : ArgN 0 false a a
inductive CallN : Nat → CDecl → Expr → Expr → Prop
  | delta : Delta d e x → EvalN i x v → CallN i d e v
  | iota : Iota d e x → EvalN i x v → CallN i d e v
end
end

mutual
theorem EvalN.of : ∀ {e v}, Eval Δ e v → ∃ n, EvalN Δ n e v
  | _, _, .erased => ⟨_, .erased⟩
  | _, _, .lit => ⟨_, .lit⟩
  | _, _, .sort => ⟨_, .sort⟩
  | _, _, .forallE => ⟨_, .forallE⟩
  | _, _, .lam => ⟨_, .lam⟩
  | _, _, .mdata h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .mdata h⟩
  | _, _, .letE h h' => let ⟨_, h⟩ := EvalN.of h; let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .letE h h'⟩
  | _, _, .constErased h => ⟨_, .constErased h⟩
  | _, _, .constValue h h' => ⟨_, .constValue h h'⟩
  | _, _, .const h h' => let ⟨_, h'⟩ := CallN.of h'; ⟨_, .const h h'⟩
  | _, _, .app h h' => let ⟨_, h⟩ := EvalN.of h; let ⟨_, h'⟩ := ApplyN.of h'; ⟨_, .app h h'⟩
  | _, _, .projErased h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .projErased h⟩
  | _, _, .proj h h₁ h₂ h₃ h₄ => let ⟨_, h⟩ := EvalN.of h; ⟨_, .proj h h₁ h₂ h₃ h₄⟩
termination_by structural _ _ h => h
theorem ApplyN.of : ∀ {f a v}, Apply Δ f a v → ∃ n, ApplyN Δ n f a v
  | _, _, _, .beta h h' => let ⟨_, h⟩ := EvalN.of h; let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .beta h h'⟩
  | _, _, _, .erased h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .erased h⟩
  | _, _, _, .value h₁ h₂ h h₃ => let ⟨_, h⟩ := ArgN.of h; ⟨_, .value h₁ h₂ h h₃⟩
  | _, _, _, .const h₁ h₂ h h' => let ⟨_, h⟩ := ArgN.of h; let ⟨_, h'⟩ := CallN.of h'; ⟨_, .const h₁ h₂ h h'⟩
termination_by structural _ _ _ h => h
theorem ArgN.of : ∀ {s a a'}, Arg Δ s a a' → ∃ n, ArgN Δ n s a a'
  | _, _, _, .strict h => let ⟨_, h⟩ := EvalN.of h; ⟨_, .strict h⟩
  | _, _, _, .lazy => ⟨_, .lazy⟩
termination_by structural _ _ _ h => h
theorem CallN.of : ∀ {d e v}, Call Δ d e v → ∃ n, CallN Δ n d e v
  | _, _, _, .delta h h' => let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .delta h h'⟩
  | _, _, _, .iota h h' => let ⟨_, h'⟩ := EvalN.of h'; ⟨_, .iota h h'⟩
termination_by structural _ _ _ h => h
end

mutual
theorem EvalN.eval : ∀ {n e v}, EvalN Δ n e v → Eval Δ e v
  | _, _, _, .erased => .erased
  | _, _, _, .lit => .lit
  | _, _, _, .sort => .sort
  | _, _, _, .forallE => .forallE
  | _, _, _, .lam => .lam
  | _, _, _, .mdata h => .mdata h.eval
  | _, _, _, .letE h h' => .letE h.eval h'.eval
  | _, _, _, .constErased h => .constErased h
  | _, _, _, .constValue h h' => .constValue h h'
  | _, _, _, .const h h' => .const h h'.call
  | _, _, _, .app h h' => .app h.eval h'.apply
  | _, _, _, .projErased h => .projErased h.eval
  | _, _, _, .proj h h₁ h₂ h₃ h₄ => .proj h.eval h₁ h₂ h₃ h₄
termination_by structural _ _ _ h => h
theorem ApplyN.apply : ∀ {n f a v}, ApplyN Δ n f a v → Apply Δ f a v
  | _, _, _, _, .beta h h' => .beta h.eval h'.eval
  | _, _, _, _, .erased h => .erased h.eval
  | _, _, _, _, .value h₁ h₂ h h₃ => .value h₁ h₂ h.arg h₃
  | _, _, _, _, .const h₁ h₂ h h' => .const h₁ h₂ h.arg h'.call
termination_by structural _ _ _ _ h => h
theorem ArgN.arg : ∀ {n s a a'}, ArgN Δ n s a a' → Arg Δ s a a'
  | _, _, _, _, .strict h => .strict h.eval
  | _, _, _, _, .lazy => .lazy
termination_by structural _ _ _ _ h => h
theorem CallN.call : ∀ {n d e v}, CallN Δ n d e v → Call Δ d e v
  | _, _, _, _, .delta h h' => .delta h h'.eval
  | _, _, _, _, .iota h h' => .iota h h'.eval
termination_by structural _ _ _ _ h => h
end

theorem EvalN.component (hv : Value Δ vs) (h : EvalN Δ n vs vs) (hfn : vs.getAppFn = .const k us)
    (hd : Δ k = some (.ctor np nf)) {i : Nat} (hi : (Model.getAppArgs vs)[i]? = some v) :
    ∃ m, m ≤ n ∧ EvalN Δ m v v := by
  induction hv generalizing n i with
  | @app f c us' d' a hvf hf hd' hval ha ih =>
    simp only [Expr.getAppFn] at hfn
    rw [hf] at hfn; cases hfn; rw [hd] at hd'; cases hd'
    cases h with
    | app h₁ h₂ =>
      cases Eval.of_value hvf h₁.eval
      cases h₂ with
      | value hf₂ hd₂ h₂ _ =>
        rw [hf] at hf₂; cases hf₂; rw [hd] at hd₂; cases hd₂
        cases h₂ with
        | strict h₂ =>
          simp only [Model.getAppArgs] at hi
          rcases Nat.lt_or_ge i (Model.getAppArgs f).length with hl | hl
          · rw [List.getElem?_append_left hl] at hi
            obtain ⟨m, hm, h⟩ := ih h₁ hf hi
            exact ⟨m, by omega, h⟩
          · rw [List.getElem?_append_right hl] at hi
            cases hj : i - (Model.getAppArgs f).length with
            | zero => rw [hj] at hi; cases hi; exact ⟨_, by omega, h₂⟩
            | succ => rw [hj] at hi; simp at hi
      | const hf₂ hd₂ _ hc =>
        rw [hf] at hf₂; cases hf₂; rw [hd] at hd₂; cases hd₂
        cases hc with | delta h => cases h | iota h => cases h
      | beta => simp [Expr.getAppFn] at hf
  | _ => simp_all [Model.getAppArgs, Expr.getAppFn]

mutual
theorem EvalN.result : ∀ {n e v}, EvalN Δ n e v → ∃ m, m ≤ n ∧ EvalN Δ m v v
  | _, _, _, .erased => ⟨_, Nat.le_refl _, .erased⟩
  | _, _, _, .lit => ⟨_, Nat.le_refl _, .lit⟩
  | _, _, _, .sort => ⟨_, Nat.le_refl _, .sort⟩
  | _, _, _, .forallE => ⟨_, Nat.le_refl _, .forallE⟩
  | _, _, _, .lam => ⟨_, Nat.le_refl _, .lam⟩
  | _, _, _, .mdata h => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, .letE _ h => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, .constErased _ => ⟨_, Nat.le_refl _, .erased⟩
  | _, _, _, .constValue h h' => ⟨_, Nat.le_refl _, .constValue h h'⟩
  | _, _, _, .const _ h => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, .app h h' =>
    let ⟨_, hi, h⟩ := h.result
    let ⟨m, hm, h⟩ := h'.result h
    ⟨m, by omega, h⟩
  | _, _, _, .projErased _ => ⟨0, by omega, .erased⟩
  | _, _, _, .proj h hfn hd _ hi =>
    let ⟨_, hj, h'⟩ := h.result
    let ⟨m, hm, h⟩ := EvalN.component (Contextual.Eval.value h.eval) h' hfn hd hi
    ⟨m, by omega, h⟩
termination_by structural _ _ _ h => h
theorem ApplyN.result : ∀ {n f a v i}, ApplyN Δ n f a v → EvalN Δ i f f → ∃ m, m ≤ i + n + 1 ∧ EvalN Δ m v v
  | _, _, _, _, _, .beta _ h, _ => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
  | _, _, _, _, _, .erased _, _ => ⟨0, by omega, .erased⟩
  | _, _, _, _, _, .value h₁ h₂ h h₃, hf =>
    let ⟨_, hm, h⟩ := h.result
    ⟨_, by omega, .app hf (.value h₁ h₂ h h₃)⟩
  | _, _, _, _, _, .const _ _ _ h, _ => let ⟨m, hm, h⟩ := h.result; ⟨m, by omega, h⟩
termination_by structural _ _ _ _ _ h => h
theorem ArgN.result : ∀ {n s a a'}, ArgN Δ n s a a' → ∃ m, m ≤ n ∧ ArgN Δ m s a' a'
  | _, _, _, _, .strict h => let ⟨m, hm, h⟩ := h.result; ⟨m, hm, .strict h⟩
  | _, _, _, _, .lazy => ⟨0, by omega, .lazy⟩
termination_by structural _ _ _ _ h => h
theorem CallN.result : ∀ {n d e v}, CallN Δ n d e v → ∃ m, m ≤ n ∧ EvalN Δ m v v
  | _, _, _, _, .delta _ h => h.result
  | _, _, _, _, .iota _ h => h.result
termination_by structural _ _ _ _ h => h
end

theorem getAppFn_mkAppN_const : (Model.mkAppN (.const c us) as).getAppFn = .const c us :=
  Model.getAppFn_mkAppN.trans rfl

theorem getAppArgs_mkAppN_const : Model.getAppArgs (Model.mkAppN (.const c us) as) = as := by
  simp [Model.getAppArgs_mkAppN, Model.getAppArgs]

theorem not_value (hd : Δ c = some (.defn ps as.length b)) : ¬ Value Δ (Model.mkAppN (.const c us) as) := by
  intro h
  obtain ⟨d, h, hv⟩ := Value.valueAt h getAppFn_mkAppN_const
  rw [hd] at h; cases h
  simp [getAppArgs_mkAppN_const] at hv

/-- `as` for the variables of `Model.lams xs b`. -/
def instN : List Expr → Expr → Expr
  | [], b => b
  | a :: as, b => instN as (Model.instantiateAt [a] as.length b)

theorem instN_eq : instN as b = Model.instantiate b as.reverse := by
  induction as generalizing b with
  | nil => exact Model.instantiateAt_nil.symm
  | cons a as ih =>
    have := Model.instantiateAt_append (us := as.reverse) (vs := [a]) (k := 0) (e := b)
    simpa [instN, ih, Model.instantiate] using this

theorem Closed.instN : ∀ {as : List Expr} {b}, Closed as.length b → (∀ a ∈ as, Closed 0 a) → Closed 0 (instN as b)
  | [], _, h, _ => h
  | a :: as, b, h, ha => Closed.instN (as := as)
      (.instantiateAt (us := [a]) h (by simpa using ha a (by simp))) fun x hx => ha x (by simp [hx])

theorem inst_instN {us : List Expr} (hu : ∀ u ∈ us, Closed 0 u) (k : Nat) : ∀ (as : List Expr) (b : Expr),
    Model.instantiateAt us k (instN as b) =
      instN (as.map (Model.instantiateAt us k)) (Model.instantiateAt us (as.length + k) b)
  | [], b => by simp [instN]
  | a :: as, b => by
    simp only [instN, List.map_cons, List.length_map, List.length_cons]
    rw [inst_instN hu k as, inst_inst hu]
    congr 3; omega

theorem inst_mkAppN {us : List Expr} (k : Nat) (f : Expr) (as : List Expr) :
    Model.instantiateAt us k (Model.mkAppN f as) =
      Model.mkAppN (Model.instantiateAt us k f) (as.map (Model.instantiateAt us k)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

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

theorem EvalN.lams : ∀ {xs as b n v}, as.length = xs.length → EvalN Δ n (Model.mkAppN (Model.lams xs b) as) v →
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
        have e : ∀ xs k, Model.instantiateAt [w] k (Model.lams xs b) =
            Model.lams (xs.zipIdx k |>.map fun x => (x.1.1, Model.instantiateAt [w] x.2 x.1.2.1, x.1.2.2))
              (Model.instantiateAt [w] (k + xs.length) b) := by
          intro xs
          induction xs with
          | nil => intro k; rfl
          | cons x xs ih => intro k; obtain ⟨n, t, bi⟩ := x; simp [Model.lams, Model.instantiateAt, ih, Nat.add_assoc, Nat.add_comm 1]
        rw [show Model.instantiate1 (Model.lams xs b) w = Model.instantiateAt [w] 0 (Model.lams xs b) from rfl, e] at h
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

end OpSem
