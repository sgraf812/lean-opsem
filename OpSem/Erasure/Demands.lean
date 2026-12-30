import OpSem.Erasure.Agree
import OpSem.Contextual.Equiv
open Lean

namespace OpSem

open Contextual (Ready)

section
variable (Δ : Name → Option CDecl)

mutual
/-- `Demands Δ e` says that the evaluation of `e` needs data where it has `◾`. It reaches a
primitive that has no result for a `◾` argument, a `cases` on `◾` that does not have exactly one alternative, or `◾`
applied to an argument without a value. -/
inductive Demands : Expr → Prop
  | mdata : Demands e → Demands (.mdata m e)
  | let₁ : Demands e → Demands (.letE n t e b nd)
  | let₂ : Eval Δ e ve → Demands (Model.instantiate1 b ve) → Demands (.letE n t e b nd)
  | const : Δ c = some d → DemandsCall d (.const c us) → Demands (.const c us)
  | appL : Demands f → Demands (.app f a)
  | app : Eval Δ f vf → DemandsApply vf a → Demands (.app f a)
  | proj : Demands s → Demands (.proj S i s)

inductive DemandsApply : Expr → Expr → Prop
  | erased : (∀ va, ¬ Eval Δ a va) → DemandsApply ◾ a
  | arg : Demands a → DemandsApply (.lam n t b bi) a
  | beta : Eval Δ a va → Demands (Model.instantiate1 b va) → DemandsApply (.lam n t b bi) a
  | argC : vf.getAppFn = .const c us → Δ c = some d →
      d.strictAt (Model.getAppArgs vf).length = true → Demands a → DemandsApply vf a
  | const : vf.getAppFn = .const c us → Δ c = some d →
      Arg Δ (d.strictAt (Model.getAppArgs vf).length) a a' → DemandsCall d (.app vf a') → DemandsApply vf a

inductive DemandsCall : CDecl → Expr → Prop
  | prim : (Model.getAppArgs e).length = n → run (Model.getAppArgs e) = none →
      ◾ ∈ Model.getAppArgs e → DemandsCall (.prim n run) e
  | cases : (Model.getAppArgs e).length = np + 1 + ni + 1 + alts.length →
      (Model.getAppArgs e)[np + 1 + ni]? = some ◾ → alts.length ≠ 1 →
      DemandsCall (.cases np ni alts) e
  | delta : Delta d e x → Demands x → DemandsCall d e
  | iota : Iota d e x → Demands x → DemandsCall d e
end

end

variable {Δ Δ' : Name → Option CDecl}

theorem DemandsCall.valueAt (h : DemandsCall Δ d e) :
    d.valueAt (Model.getAppArgs e).length = false := by
  cases h with
  | prim hn => simp [hn]
  | cases hn => simp [hn]
  | delta hd => exact hd.valueAt
  | iota hd => exact hd.valueAt

mutual
theorem Demands.not_eval : ∀ {e v}, Demands Δ e → ¬ Eval Δ e v
  | _, _, .mdata h, .mdata h' => h.not_eval h'
  | _, _, .let₁ h, .letE h' _ => h.not_eval h'
  | _, _, .let₂ he h, .letE he' h' => h.not_eval (Eval.det he he' ▸ h')
  | _, _, .const hd h, .constErased hd' => by
    rw [hd] at hd'; cases hd'; cases h with | delta h => cases h | iota h => cases h
  | _, _, .const hd h, .constValue hd' hv => by
    rw [hd] at hd'; cases hd'; have := h.valueAt; simp_all [Model.getAppArgs]
  | _, _, .const hd h, .const hd' h' => by
    rw [hd] at hd'; cases hd'; exact h.not_call h'
  | _, _, .appL h, .app h' _ => h.not_eval h'
  | _, _, .app hf h, .app hf' h' => h.not_apply (Eval.det hf hf' ▸ h')
  | _, _, .proj h, .projErased h' => h.not_eval h'
  | _, _, .proj h, .proj h' _ _ _ _ => h.not_eval h'
termination_by structural _ _ h => h

theorem DemandsApply.not_apply : ∀ {f a v}, DemandsApply Δ f a → ¬ Apply Δ f a v
  | _, _, _, .erased h, h' => by
    cases h' with
    | erased ha => exact h _ ha
    | value hfn => simp at hfn
    | const hfn => simp at hfn
  | _, _, _, .arg h, h' => by
    cases h' with
    | beta ha => exact h.not_eval ha
    | value hfn => simp [Expr.getAppFn] at hfn
    | const hfn => simp [Expr.getAppFn] at hfn
  | _, _, _, .beta ha h, h' => by
    cases h' with
    | beta ha' hb => exact h.not_eval (Eval.det ha ha' ▸ hb)
    | value hfn => simp [Expr.getAppFn] at hfn
    | const hfn => simp [Expr.getAppFn] at hfn
  | _, _, _, .argC hfn hd hs h, h' => by
    cases h' with
    | beta => simp [Expr.getAppFn] at hfn
    | erased => simp at hfn
    | value hfn' hd' harg =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      rw [hs] at harg; cases harg with | strict ha => exact h.not_eval ha
    | const hfn' hd' harg =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      rw [hs] at harg; cases harg with | strict ha => exact h.not_eval ha
  | _, _, _, .const hfn hd harg h, h' => by
    cases h' with
    | beta => simp [Expr.getAppFn] at hfn
    | erased => simp at hfn
    | value hfn' hd' _ hv =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      have := h.valueAt; simp_all [Model.getAppArgs]
    | const hfn' hd' harg' hc =>
      rw [hfn] at hfn'; cases hfn'; rw [hd] at hd'; cases hd'
      have := harg.arg_eq.symm.trans harg'.arg_eq; cases this
      exact h.not_call hc
termination_by structural _ _ _ h => h

theorem DemandsCall.not_call : ∀ {d e v}, DemandsCall Δ d e → ¬ Call Δ d e v
  | _, _, _, .prim _ hrun _, h' => by
    cases h' with
    | delta hd => cases hd with | prim _ hrun' => rw [hrun] at hrun'; cases hrun'
    | iota hd => cases hd
  | _, _, _, .cases _ hm hal, h' => by
    cases h' with
    | delta hd => cases hd
    | iota hd => cases hd with
      | ctor _ hm' hk => rw [hm] at hm'; cases hm'; simp at hk
      | erased _ _ hcs => simp [hcs] at hal
      | lit _ hm' => rw [hm] at hm'; cases hm'
  | _, _, _, .delta hd h, h' => by
    cases h' with
    | delta hd' he =>
      have := hd.delta_eq.symm.trans hd'.delta_eq; cases this; exact h.not_eval he
    | iota hd' => cases hd <;> cases hd'
  | _, _, _, .iota hd h, h' => by
    cases h' with
    | delta hd' => cases hd <;> cases hd'
    | iota hd' he =>
      have := hd.iota_eq.symm.trans hd'.iota_eq; cases this; exact h.not_eval he
termination_by structural _ _ _ h => h
end

theorem Value.eq_erased (h : Value Δ v) (hv : v.getAppFn = ◾) : v = ◾ :=
  (Contextual.Value.eval h).headErased hv

def Covers (Δ Δ' : Name → Option CDecl) : Prop := ∀ c, (Δ c).isSome → (Δ' c).isSome

theorem ErΔ.lookup (hΔ : ErΔ Δ Δ') (hcov : Covers Δ Δ') (hd : Δ c = some d) :
    ∃ d', Δ' c = some d' ∧ ErD d d' := by
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (hcov c (by simp [hd]))
  exact ⟨d', hd', hΔ _ _ _ hd hd'⟩

theorem Delta.er_or_demands (h : Delta d e x) (hD : ErD d d')
    (hl : Model.getAppLevels e = Model.getAppLevels e')
    (hsp : Ers (Model.getAppArgs e) (Model.getAppArgs e')) :
    (∃ x', Delta d' e' x' ∧ Er x x') ∨ DemandsCall Δ' d' e' := by
  cases h with
  | defn hn => cases hD with
    | defn hv => exact .inl ⟨_, .defn (hsp.length_eq ▸ hn), Er.mkAppN (hl ▸ hv _) hsp⟩
  | prim hn hrun =>
    cases hD with
    | prim hr =>
      rename_i n run
      cases hx' : run (Model.getAppArgs e') with
      | some x' => exact .inl ⟨x', .prim (hsp.length_eq ▸ hn) hx', hr.agree hsp hrun hx'⟩
      | none =>
        rcases hr.defined hsp hrun with ⟨_, h⟩ | h
        · rw [hx'] at h; cases h
        · exact .inr (.prim (hsp.length_eq ▸ hn) hx' h)

theorem Iota.er_or_demands (h : Iota d e x) (hD : ErD d d')
    (hsp : Ers (Model.getAppArgs e) (Model.getAppArgs e')) (hr : Ready Δ' d' e') :
    (∃ x', Iota d' e' x' ∧ Er x x') ∨ DemandsCall Δ' d' e' := by
  cases h with
  | ctor hn hm hk hj hnf hsat hmin =>
    cases hD
    obtain ⟨vm', hm', hvm⟩ := hsp.get_left hm
    obtain ⟨minor', hmin', hmi⟩ := hsp.get_left hmin
    rcases hvm.spine hk with he | ⟨hk', hsp'⟩
    · cases Value.eq_erased (Ready.arg hr hm' (by simp [CDecl.strictAt])) he
      by_cases hal : List.length ‹List (Name × Nat)› = 1
      · obtain ⟨⟨k', nf'⟩, rfl⟩ := List.length_eq_one_iff.mp hal
        simp only [List.map_cons, List.map_nil, List.idxOf?_singleton] at hj hnf
        split at hj
        · cases hj
          cases hnf
          exact .inl ⟨_, .erased (hsp.length_eq ▸ hn) hm' rfl hmin',
            Er.mkAppN hmi (Ers.replicate_of (by simp [hsat]))⟩
        · cases hj
      · exact .inr (.cases (hsp.length_eq ▸ hn) hm' hal)
    · exact .inl ⟨_, .ctor (hsp.length_eq ▸ hn) hm' hk' hj hnf (hsp'.length_eq ▸ hsat) hmin',
        Er.mkAppN hmi hsp'.drop⟩
  | erased hn hm hcs hmin =>
    cases hD
    obtain ⟨vm', hm', hvm⟩ := hsp.get_left hm
    obtain ⟨minor', hmin', hmi⟩ := hsp.get_left hmin
    cases Er.ofErased hvm
    exact .inl ⟨_, .erased (hsp.length_eq ▸ hn) hm' hcs hmin', Er.mkAppN hmi (Ers.refl _)⟩
  | lit hn hm hcs hmin =>
    cases hD
    obtain ⟨vm', hm', hvm⟩ := hsp.get_left hm
    obtain ⟨minor', hmin', hmi⟩ := hsp.get_left hmin
    rcases Er.lit_left hvm with rfl | rfl
    · refine .inr (.cases (hsp.length_eq ▸ hn) hm' fun h => ?_)
      have := congrArg List.length hcs
      simp [h] at this
    · refine .inl ⟨_, .lit (hsp.length_eq ▸ hn) hm' hcs hmin', ?_⟩
      split
      · exact hmi
      · exact .app hmi .lit

theorem Eval.erased_or_demands : (∃ v', Eval Δ' ◾ v' ∧ Er v v') ∨ Demands Δ' ◾ :=
  .inl ⟨◾, .erased, .erased⟩

theorem Apply.erased_or_demands :
    (∃ v', Apply Δ' ◾ a' v' ∧ Er v v') ∨ DemandsApply Δ' ◾ a' := by
  by_cases h : ∃ va, Eval Δ' a' va
  · obtain ⟨_, h⟩ := h
    exact .inl ⟨◾, .erased h, .erased⟩
  · exact .inr (.erased fun _ ha => h ⟨_, ha⟩)

mutual
theorem Eval.er_or_demands (hΔ : ErΔ Δ Δ') (hcov : Covers Δ Δ') :
    ∀ {e v e'}, Eval Δ e v → Er e e' → (∃ v', Eval Δ' e' v' ∧ Er v v') ∨ Demands Δ' e'
  | _, _, _, .erased, her => by cases Er.ofErased her; exact Eval.erased_or_demands
  | _, _, _, .lit, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | lit => exact .inl ⟨_, .lit, .lit⟩
  | _, _, _, .sort, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | sort => exact .inl ⟨_, .sort, .sort⟩
  | _, _, _, .forallE, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | forallE ht hb => exact .inl ⟨_, .forallE, .forallE ht hb⟩
  | _, _, _, .lam, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | lam ht hb => exact .inl ⟨_, .lam, .lam ht hb⟩
  | _, _, _, .mdata h, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | mdata hm =>
      rcases Eval.er_or_demands hΔ hcov h hm with ⟨v', h', hv⟩ | hb
      · exact .inl ⟨v', .mdata h', hv⟩
      · exact .inr (.mdata hb)
  | _, _, _, .letE h₁ h₂, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | letE _ hv hb =>
      rcases Eval.er_or_demands hΔ hcov h₁ hv with ⟨ve', h₁', hve⟩ | hbl
      · rcases Eval.er_or_demands hΔ hcov h₂ (hb.instantiate1 hve) with ⟨v', h₂', hv'⟩ | hbl
        · exact .inl ⟨v', .letE h₁' h₂', hv'⟩
        · exact .inr (.let₂ h₁' hbl)
      · exact .inr (.let₁ hbl)
  | _, _, _, .constErased hd, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | const =>
      obtain ⟨d', hd', hD⟩ := hΔ.lookup hcov hd
      cases hD
      exact .inl ⟨_, .constErased hd', .mvar⟩
  | _, _, _, .constValue hd hv, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | const =>
      obtain ⟨d', hd', hD⟩ := hΔ.lookup hcov hd
      exact .inl ⟨_, .constValue hd' (hD.valueAt ▸ hv), .const⟩
  | _, _, _, .const hd hc, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | const =>
      obtain ⟨d', hd', hD⟩ := hΔ.lookup hcov hd
      rcases Call.er_or_demands hΔ hcov hc hD (e' := .const _ _) rfl .nil (.const hd') with ⟨v', hc', hv⟩ | hb
      · exact .inl ⟨v', .const hd' hc', hv⟩
      · exact .inr (.const hd' hb)
  | _, _, _, .app hf ha, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | app hf' ha' =>
      rcases Eval.er_or_demands hΔ hcov hf hf' with ⟨vf', h₁, hvf⟩ | hb
      · rcases Apply.er_or_demands hΔ hcov ha hvf (Contextual.Eval.value h₁) ha' with ⟨v', h₂, hv⟩ | hb
        · exact .inl ⟨v', .app h₁ h₂, hv⟩
        · exact .inr (.app h₁ hb)
      · exact .inr (.appL hb)
  | _, _, _, .projErased hs, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | proj hes =>
      rcases Eval.er_or_demands hΔ hcov hs hes with ⟨vs', hs', hvs⟩ | hb
      · cases Er.ofErased hvs
        exact .inl ⟨_, .projErased hs', .mvar⟩
      · exact .inr (.proj hb)
  | _, _, _, .proj hs hk hd hn hi, her => by
    cases her with
    | erased => exact Eval.erased_or_demands
    | proj hes =>
      rcases Eval.er_or_demands hΔ hcov hs hes with ⟨vs', hs', hvs⟩ | hb
      · rcases hvs.spine hk with he | ⟨hk', hsp⟩
        · cases Value.eq_erased (Contextual.Eval.value hs') he
          exact .inl ⟨_, .projErased hs', .erased⟩
        · obtain ⟨d', hd', hD⟩ := hΔ.lookup hcov hd
          cases hD
          obtain ⟨w', hw', her'⟩ := hsp.get_left hi
          exact .inl ⟨w', .proj hs' hk' hd' (hsp.length_eq ▸ hn) hw', her'⟩
      · exact .inr (.proj hb)
termination_by structural _ _ _ h => h

theorem Apply.er_or_demands (hΔ : ErΔ Δ Δ') (hcov : Covers Δ Δ') :
    ∀ {f a v f' a'}, Apply Δ f a v → Er f f' → Value Δ' f' → Er a a' →
      (∃ v', Apply Δ' f' a' v' ∧ Er v v') ∨ DemandsApply Δ' f' a'
  | _, _, _, _, _, .beta ha hb, hef, _, hea => by
    cases hef with
    | erased => exact Apply.erased_or_demands
    | lam _ heb =>
      rcases Eval.er_or_demands hΔ hcov ha hea with ⟨va', ha', hva⟩ | hbl
      · rcases Eval.er_or_demands hΔ hcov hb (heb.instantiate1 hva) with ⟨v', hb', hv⟩ | hbl
        · exact .inl ⟨v', .beta ha' hb', hv⟩
        · exact .inr (.beta ha' hbl)
      · exact .inr (.arg hbl)
  | _, _, _, _, _, .erased _, hef, _, _ => by cases Er.ofErased hef; exact Apply.erased_or_demands
  | _, _, _, _, _, .value hfn hd harg hv, hef, hf', hea => by
    rcases hef.spine hfn with he | ⟨hfn', hsp⟩
    · cases Value.eq_erased hf' he; exact Apply.erased_or_demands
    · obtain ⟨d', hd', hD⟩ := hΔ.lookup hcov hd
      rcases Arg.er_or_demands hΔ hcov harg hea with ⟨x', harg', hx⟩ | ⟨hs, hb⟩
      · rw [hD.strictAt, hsp.length_eq] at harg'
        rw [hD.valueAt, hsp.length_eq] at hv
        exact .inl ⟨_, .value hfn' hd' harg' hv, .app hef hx⟩
      · rw [hD.strictAt, hsp.length_eq] at hs
        exact .inr (.argC hfn' hd' hs hb)
  | _, _, _, _, _, .const hfn hd harg hc, hef, hf', hea => by
    rcases hef.spine hfn with he | ⟨hfn', hsp⟩
    · cases Value.eq_erased hf' he; exact Apply.erased_or_demands
    · obtain ⟨d', hd', hD⟩ := hΔ.lookup hcov hd
      rcases Arg.er_or_demands hΔ hcov harg hea with ⟨x', harg', hx⟩ | ⟨hs, hb⟩
      · rw [hD.strictAt, hsp.length_eq] at harg'
        rcases Call.er_or_demands hΔ hcov hc hD (e' := .app _ _)
          ((Model.getAppLevels_eq hfn).trans (Model.getAppLevels_eq hfn').symm)
          (hsp.append (.cons hx .nil))
          (.app hf' hfn' hd' (Contextual.Arg.value harg')) with ⟨v', hc', hv⟩ | hb
        · exact .inl ⟨v', .const hfn' hd' harg' hc', hv⟩
        · exact .inr (.const hfn' hd' harg' hb)
      · rw [hD.strictAt, hsp.length_eq] at hs
        exact .inr (.argC hfn' hd' hs hb)
termination_by structural _ _ _ _ _ h => h

theorem Arg.er_or_demands (hΔ : ErΔ Δ Δ') (hcov : Covers Δ Δ') :
    ∀ {s a x a'}, Arg Δ s a x → Er a a' →
      (∃ x', Arg Δ' s a' x' ∧ Er x x') ∨ (s = true ∧ Demands Δ' a')
  | _, _, _, _, .strict h, hea => by
    rcases Eval.er_or_demands hΔ hcov h hea with ⟨x', h', hx⟩ | hb
    · exact .inl ⟨x', .strict h', hx⟩
    · exact .inr ⟨rfl, hb⟩
  | _, _, _, _, .lazy, hea => .inl ⟨_, .lazy, hea⟩
termination_by structural _ _ _ _ h => h

theorem Call.er_or_demands (hΔ : ErΔ Δ Δ') (hcov : Covers Δ Δ') :
    ∀ {d e v d' e'}, Call Δ d e v → ErD d d' →
      Model.getAppLevels e = Model.getAppLevels e' →
      Ers (Model.getAppArgs e) (Model.getAppArgs e') → Ready Δ' d' e' →
      (∃ v', Call Δ' d' e' v' ∧ Er v v') ∨ DemandsCall Δ' d' e'
  | _, _, _, _, _, .delta hd he, hD, hl, hsp, _ => by
    rcases Delta.er_or_demands hd hD hl hsp with ⟨x', hd', hx⟩ | hb
    · rcases Eval.er_or_demands hΔ hcov he hx with ⟨v', he', hv⟩ | hb
      · exact .inl ⟨v', .delta hd' he', hv⟩
      · exact .inr (.delta hd' hb)
    · exact .inr hb
  | _, _, _, _, _, .iota hd he, hD, _, hsp, hr' => by
    rcases Iota.er_or_demands hd hD hsp hr' with ⟨x', hd', hx⟩ | hb
    · rcases Eval.er_or_demands hΔ hcov he hx with ⟨v', he', hv⟩ | hb
      · exact .inl ⟨v', .iota hd' he', hv⟩
      · exact .inr (.iota hd' hb)
    · exact .inr hb
termination_by structural _ _ _ _ _ h => h
end

theorem Eval.lit_or_demands (hΔ : ErΔ Δ Δ') (hcov : Covers Δ Δ')
    (h : Eval Δ e (.lit l)) (hr : Er e e') :
    Eval Δ' e' (.lit l) ∨ Eval Δ' e' ◾ ∨ Demands Δ' e' := by
  rcases Eval.er_or_demands hΔ hcov h hr with ⟨v', h', hv⟩ | hb
  · rcases Er.lit_left hv with rfl | rfl
    · exact .inr (.inl h')
    · exact .inl h'
  · exact .inr (.inr hb)

theorem Eval.er_or_demands_of_check (m : Name → Option (CDecl × Expr))
    (hc : ∀ c d b, m c = some (d, b) → d.check b = true)
    (hp : ∀ c d b, m c = some (d, b) → d.PrimOK)
    (h : Eval (fun c => (m c).map Prod.fst) e v) (hr : Er e e') :
    (∃ v', Eval (fun c => (m c).map fun p => p.1.withBody p.2) e' v' ∧ Er v v') ∨
      Demands (fun c => (m c).map fun p => p.1.withBody p.2) e' :=
  Eval.er_or_demands (ErΔ.of_check m hc hp) (fun c => by simp) h hr

end OpSem
