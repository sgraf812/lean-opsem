import OpSem.BigStep.Rel
import OpSem.Erasure.Reduce
import OpSem.BigStep.Correct
import OpSem.Erasure.Check
open Lean

namespace OpSem

section Erasure

variable {Δ Δ' : Name → Option CDecl}

theorem Eval.headErased (h : Eval Δ e v) (he : e.getAppFn = ◾) : v = ◾ := by
  induction e generalizing v with
  | app f a ihf _ =>
    cases h with
    | app hf ha =>
      cases ihf hf (by simpa [Expr.getAppFn] using he)
      cases ha with
      | erased => rfl
      | value hfn => simp at hfn
      | const hfn => simp at hfn
  | mvar m => cases h; rfl
  | _ => simp [Expr.getAppFn] at he

theorem Apply.headErased (h : Apply Δ f a v) (hf : f.getAppFn = ◾) : v = ◾ := by
  cases h with
  | beta => simp [Expr.getAppFn] at hf
  | erased => rfl
  | value hfn => rw [hfn] at hf; simp at hf
  | const hfn => rw [hfn] at hf; simp at hf

theorem Eval.er_of_head (h : Eval Δ' e v) (he : e.getAppFn = ◾) : Er w v := by
  rw [h.headErased he]; exact .erased

mutual
theorem Eval.er (hΔ : ErΔ Δ Δ') :
    ∀ {e v e' v'}, Eval Δ e v → Er e e' → Eval Δ' e' v' → Er v v'
  | _, _, _, _, .erased, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | mvar => cases h'; exact .mvar
  | _, _, _, _, .lit, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | lit => cases h'; exact .lit
  | _, _, _, _, .sort, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | sort => cases h'; exact .sort
  | _, _, _, _, .forallE, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | forallE ht hb => cases h'; exact .forallE ht hb
  | _, _, _, _, .lam, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | lam ht hb => cases h'; exact .lam ht hb
  | _, _, _, _, .mdata h, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | mdata hm => cases h' with | mdata h' => exact Eval.er hΔ h hm h'
  | _, _, _, _, .letE h₁ h₂, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | letE _ hv hb =>
      cases h' with
      | letE h₁' h₂' => exact Eval.er hΔ h₂ (hb.instantiate1 (Eval.er hΔ h₁ hv h₁')) h₂'
  | _, _, _, _, .constErased hd, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | const =>
      cases h' with
      | constErased => exact .erased
      | constValue hd' hv' => cases hΔ _ _ _ hd hd'; simp  at hv'
      | const hd' hc' => cases hΔ _ _ _ hd hd'; exact (Call.not_erased hc').elim
  | _, _, _, _, .constValue hd hv, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | const =>
      cases h' with
      | constErased hd' => cases hΔ _ _ _ hd hd'; simp  at hv
      | constValue => exact .const
      | const hd' hc' =>
        have := Call.valueAt hc'
        rw [← (hΔ _ _ _ hd hd').valueAt] at this
        simp [Model.getAppArgs] at this; simp [this] at hv
  | _, _, _, _, .const hd hc, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | const =>
      cases h' with
      | constErased hd' => cases hΔ _ _ _ hd hd'; exact (Call.not_erased hc).elim
      | constValue hd' hv' =>
        have := Call.valueAt hc
        rw [(hΔ _ _ _ hd hd').valueAt] at this
        simp [Model.getAppArgs] at this; simp [this] at hv'
      | const hd' hc' => exact Call.er hΔ hc (hΔ _ _ _ hd hd') (e' := .const _ _) rfl .nil hc'
  | _, _, _, _, .app hf ha, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | app hf' ha' =>
      cases h' with
      | app hf₂ ha₂ => exact Apply.er hΔ ha (Eval.er hΔ hf hf' hf₂) ha' ha₂
  | _, _, _, _, .projErased hs, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | proj hes =>
      cases h' with
      | projErased => exact .erased
      | proj hs' hk' =>
        have h := Er.ofErased (Eval.er hΔ hs hes hs')
        subst h; simp at hk'
  | _, _, _, _, .proj hs hk hd hn hv, her, h' => by
    cases her with
    | erased => exact h'.er_of_head rfl
    | proj hes =>
      cases h' with
      | projErased => exact .erased
      | proj hs' hk' hd' hn' hv' =>
        rcases (Eval.er hΔ hs hes hs').spine hk with h | ⟨h, hsp⟩
        · simp [hk'] at h
        · rw [hk'] at h
          cases h
          cases hΔ _ _ _ hd hd'
          exact hsp.get hv hv'
termination_by structural _ _ _ _ h => h

theorem Apply.er (hΔ : ErΔ Δ Δ') :
    ∀ {f a v f' a' v'}, Apply Δ f a v → Er f f' → Er a a' → Apply Δ' f' a' v' → Er v v'
  | _, _, _, _, _, _, .beta ha hb, hf, har, h' => by
    cases hf with
    | erased => rw [h'.headErased rfl]; exact .erased
    | lam _ hb' =>
      cases h' with
      | beta ha' hb₂ => exact Eval.er hΔ hb (hb'.instantiate1 (Eval.er hΔ ha har ha')) hb₂
      | value hfn => simp [Expr.getAppFn] at hfn
      | const hfn => simp [Expr.getAppFn] at hfn
  | _, _, _, _, _, _, .erased _, hf, _, h' => by
    cases hf with
    | erased => rw [h'.headErased rfl]; exact .erased
    | mvar => rw [h'.headErased rfl]; exact .erased
  | _, _, _, _, _, _, .value hfn hd harg hv, hf, har, h' => by
    rcases hf.spine hfn with he | ⟨hfn', hsp⟩
    · rw [h'.headErased he]; exact .erased
    · cases h' with
      | beta => simp [Expr.getAppFn] at hfn'
      | erased => simp at hfn'
      | value hfn₂ hd₂ harg₂ =>
        rw [hfn'] at hfn₂
        cases hfn₂
        have hD := hΔ _ _ _ hd hd₂
        rw [← hD.strictAt, ← hsp.length_eq] at harg₂
        exact .app hf (Arg.er hΔ harg har harg₂)
      | const hfn₂ hd₂ _ hc₂ =>
        rw [hfn'] at hfn₂
        cases hfn₂
        have := Call.valueAt hc₂
        rw [← (hΔ _ _ _ hd hd₂).valueAt] at this
        simp [Model.getAppArgs, ← hsp.length_eq] at this; simp [this] at hv
  | _, _, _, _, _, _, .const hfn hd harg hc, hf, har, h' => by
    rcases hf.spine hfn with he | ⟨hfn', hsp⟩
    · rw [h'.headErased he]; exact .erased
    · cases h' with
      | beta => simp [Expr.getAppFn] at hfn'
      | erased => simp at hfn'
      | value hfn₂ hd₂ _ hv₂ =>
        rw [hfn'] at hfn₂
        cases hfn₂
        have := Call.valueAt hc
        rw [(hΔ _ _ _ hd hd₂).valueAt] at this
        simp [Model.getAppArgs, hsp.length_eq] at this; simp [this] at hv₂
      | const hfn₂ hd₂ harg₂ hc₂ =>
        rw [hfn'] at hfn₂
        cases hfn₂
        have hD := hΔ _ _ _ hd hd₂
        rw [← hD.strictAt, ← hsp.length_eq] at harg₂
        have ha := Arg.er hΔ harg har harg₂
        exact Call.er hΔ hc hD (e' := .app _ _)
          ((Model.getAppLevels_eq hfn).trans (Model.getAppLevels_eq hfn').symm) (hsp.append (.cons ha .nil)) hc₂
termination_by structural _ _ _ _ _ _ h => h

theorem Arg.er (hΔ : ErΔ Δ Δ') :
    ∀ {s a x a' x'}, Arg Δ s a x → Er a a' → Arg Δ' s a' x' → Er x x'
  | _, _, _, _, _, .strict h, har, h' => by
    cases h' with | strict h' => exact Eval.er hΔ h har h'
  | _, _, _, _, _, .lazy, har, h' => by
    cases h'; exact har
termination_by structural _ _ _ _ _ h => h

theorem Call.er (hΔ : ErΔ Δ Δ') :
    ∀ {d e v d' e' v'}, Call Δ d e v → ErD d d' →
      Model.getAppLevels e = Model.getAppLevels e' →
      Ers (Model.getAppArgs e) (Model.getAppArgs e') → Call Δ' d' e' v' → Er v v'
  | _, _, _, _, _, _, .delta hd he, hD, hl, hsp, h' => by
    cases h' with
    | delta hd' he' => exact Eval.er hΔ he (Delta.er hd hD hl hsp hd') he'
    | iota hd' => cases hd <;> cases hD <;> cases hd'
  | _, _, _, _, _, _, .iota hd he, hD, _, hsp, h' => by
    cases h' with
    | delta hd' => cases hd <;> cases hD <;> cases hd'
    | iota hd' he' => exact Eval.er hΔ he (Iota.er hd hD hsp hd') he'
termination_by structural _ _ _ _ _ _ h => h
end

theorem Eval.er_of_check (m : Name → Option (CDecl × Expr))
    (hc : ∀ c d b, m c = some (d, b) → d.check b = true)
    (hp : ∀ c d b, m c = some (d, b) → d.PrimOK)
    (h : Eval (fun c => (m c).map Prod.fst) e v)
    (h' : Eval (fun c => (m c).map fun p => p.1.withBody p.2) e v') :
    Er v v' :=
  Eval.er (ErΔ.of_check m hc hp) h (Er.refl e) h'

end Erasure

end OpSem
