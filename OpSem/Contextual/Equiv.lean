import OpSem.Contextual.Step
import OpSem.BigStep.Correct
open Lean

namespace OpSem.Contextual

variable {Δ : Name → Option CDecl}

theorem Step.red (h : Red Δ r c) : Step Δ r c := Step.ctx (K := []) ECtx.nil h

theorem Step.wrap (hF : EFrame Δ F) (h : Step Δ e e') : Step Δ (F.plug e) (F.plug e') := by
  cases h with
  | ctx hK hr =>
    have h := Step.ctx (ECtx.append hK hF) hr
    rw [Ctx.plug_append, Ctx.plug_append] at h
    exact h

theorem Steps.wrap (hF : EFrame Δ F) : Steps Δ e e' → Steps Δ (F.plug e) (F.plug e') :=
  Star.map F.plug (Step.wrap hF)

theorem Arg.ofEval (h : s = true → Eval Δ a a) : Arg Δ s a a := by
  cases s with
  | false => exact .lazy
  | true => exact .strict (h rfl)

theorem Value.eval (h : Value Δ v) : Eval Δ v v := by
  induction h with
  | erased => exact .erased
  | lit => exact .lit
  | lam => exact .lam
  | sort => exact .sort
  | forallE => exact .forallE
  | const hd hv => exact .constValue hd hv
  | app _ hfn hd hv _ ihf iha => exact .app ihf (.value hfn hd (Arg.ofEval iha) hv)

theorem Eval.of_value (hv : Value Δ v) (h : Eval Δ v w) : w = v := Eval.det h (Value.eval hv)

mutual
theorem Eval.value : ∀ {e v}, Eval Δ e v → Value Δ v
  | _, _, .erased => .erased
  | _, _, .lit => .lit
  | _, _, .sort => .sort
  | _, _, .forallE => .forallE
  | _, _, .lam => .lam
  | _, _, .mdata h => Eval.value h
  | _, _, .letE _ h => Eval.value h
  | _, _, .constErased _ => .erased
  | _, _, .constValue hd hv => .const hd hv
  | _, _, .const _ hc => Call.value hc
  | _, _, .app hf ha => Apply.value ha (Eval.value hf)
  | _, _, .projErased _ => .erased
  | _, _, .proj hs hk hd _ hi => Value.arg (Eval.value hs) hk hd hi rfl
termination_by structural _ _ h => h

theorem Apply.value : ∀ {f a v}, Apply Δ f a v → Value Δ f → Value Δ v
  | _, _, _, .beta _ hb, _ => Eval.value hb
  | _, _, _, .erased _, _ => .erased
  | _, _, _, .value hfn hd harg hv, hf => .app hf hfn hd hv (Arg.value harg)
  | _, _, _, .const _ _ _ hc, _ => Call.value hc
termination_by structural _ _ _ h => h

theorem Arg.value : ∀ {s a a'}, Arg Δ s a a' → s = true → Value Δ a'
  | _, _, _, .strict h, _ => Eval.value h
  | _, _, _, .lazy, h => nomatch h
termination_by structural _ _ _ h => h

theorem Call.value : ∀ {d e v}, Call Δ d e v → Value Δ v
  | _, _, _, .delta _ he => Eval.value he
  | _, _, _, .iota _ he => Eval.value he
termination_by structural _ _ _ h => h
end

mutual
theorem Eval.steps : ∀ {e v}, Eval Δ e v → Steps Δ e v
  | _, _, .erased => .refl
  | _, _, .lit => .refl
  | _, _, .sort => .refl
  | _, _, .forallE => .refl
  | _, _, .lam => .refl
  | _, _, .mdata h =>
    Star.trans (Steps.wrap (F := .mdata _) .mdata (Eval.steps h))
      (.single (Step.red (.mdata (Eval.value h))))
  | _, _, .letE h hb =>
    Star.trans (Steps.wrap (F := .letE _ _ _ _) .letE (Eval.steps h))
      (.step (Step.red (.zeta (Eval.value h))) (Eval.steps hb))
  | _, _, .constErased hd => .single (Step.red (.constErased hd))
  | _, _, .constValue _ _ => .refl
  | _, _, .const hd hc => Call.steps hc (.const hd)
  | _, _, .app hf ha =>
    Star.trans (Steps.wrap (F := .appL _) .appL (Eval.steps hf)) (Apply.steps ha (Eval.value hf))
  | _, _, .projErased hs =>
    Star.trans (Steps.wrap (F := .proj _ _) .proj (Eval.steps hs)) (.single (Step.red .projErased))
  | _, _, .proj hs hk hd hn hi =>
    Star.trans (Steps.wrap (F := .proj _ _) .proj (Eval.steps hs))
      (.single (Step.red (.proj (Eval.value hs) hk hd hn hi)))
termination_by structural _ _ h => h

theorem Apply.steps : ∀ {f a v}, Apply Δ f a v → Value Δ f → Steps Δ (.app f a) v
  | _, _, _, .beta ha hb, hf =>
    Star.trans (Steps.wrap (F := .appR _) (.appR hf .lam) (Eval.steps ha))
      (.step (Step.red (.beta (Eval.value ha))) (Eval.steps hb))
  | _, _, _, .erased ha, hf =>
    Star.trans (Steps.wrap (F := .appR _) (.appR hf .erased) (Eval.steps ha))
      (.single (Step.red (.erasedApp (Eval.value ha))))
  | _, _, _, .value hfn hd harg _, hf => Arg.steps harg (fun hs => .const hfn hd hs) hf
  | _, _, _, .const hfn hd harg hc, hf =>
    Star.trans (Arg.steps harg (fun hs => .const hfn hd hs) hf)
      (Call.steps hc (.app hf hfn hd (Arg.value harg)))
termination_by structural _ _ _ h => h

theorem Arg.steps : ∀ {f s a a'}, Arg Δ s a a' → (s = true → Strict Δ f) → Value Δ f →
    Steps Δ (.app f a) (.app f a')
  | _, _, _, _, .strict h, hs, hf => Steps.wrap (F := .appR _) (.appR hf (hs rfl)) (Eval.steps h)
  | _, _, _, _, .lazy, _, _ => .refl
termination_by structural _ _ _ _ h => h

theorem Call.steps : ∀ {d e v}, Call Δ d e v → Ready Δ d e → Steps Δ e v
  | _, _, _, .delta hd he, hr => .step (Step.red (.delta hr hd)) (Eval.steps he)
  | _, _, _, .iota hd he, hr => .step (Step.red (.iota hr hd)) (Eval.steps he)
termination_by structural _ _ _ h => h
end

theorem Ready.arg (h : Ready Δ d e) (hw : (Model.getAppArgs e)[j]? = some w)
    (hs : d.strictAt j = true) : Value Δ w := by
  cases h with
  | const => simp [Model.getAppArgs] at hw
  | @app f c us d a hf hfn hd ha =>
    simp only [Model.getAppArgs] at hw
    rcases Nat.lt_or_ge j (Model.getAppArgs f).length with hj | hj
    · rw [List.getElem?_append_left hj] at hw
      exact Value.arg hf hfn hd hw hs
    · rw [List.getElem?_append_right hj] at hw
      cases hk : j - (Model.getAppArgs f).length with
      | zero =>
        rw [hk] at hw
        cases hw
        have : j = (Model.getAppArgs f).length := by omega
        subst this
        exact ha hs
      | succ k => rw [hk] at hw; simp at hw

theorem Ready.eval (hr : Ready Δ d e) (hc : Call Δ d e v) : Eval Δ e v := by
  cases hr with
  | const hd => exact .const hd hc
  | app hf hfn hd hs => exact .app (Value.eval hf) (.const hfn hd (Arg.ofEval fun h => Value.eval (hs h)) hc)

theorem Red.eval (hr : Red Δ r c) (h : Eval Δ c v) : Eval Δ r v := by
  cases hr with
  | constErased hd => rw [Eval.of_value .erased h]; exact .constErased hd
  | erasedApp ha => rw [Eval.of_value .erased h]; exact .app .erased (.erased (Value.eval ha))
  | mdata => exact .mdata h
  | beta ha => exact .app .lam (.beta (Value.eval ha) h)
  | zeta hv => exact .letE (Value.eval hv) h
  | projErased => rw [Eval.of_value .erased h]; exact .projErased .erased
  | proj hv hk hd hn hi =>
    rw [Eval.of_value (Value.arg hv hk hd hi rfl) h]
    exact .proj (Value.eval hv) hk hd hn hi
  | delta hr hd => exact Ready.eval hr (.delta hd h)
  | iota hr hd => exact Ready.eval hr (.iota hd h)

theorem EFrame.eval (hF : EFrame Δ F) (H : ∀ {w}, Eval Δ c w → Eval Δ r w) :
    ∀ {w}, Eval Δ (F.plug c) w → Eval Δ (F.plug r) w := by
  intro w h
  cases hF with
  | appL => cases h with | app hf ha => exact .app (H hf) ha
  | appR hf hs =>
    cases h with
    | app hf' ha =>
      cases Eval.of_value hf hf'
      cases ha with
      | beta ha hb => exact .app hf' (.beta (H ha) hb)
      | erased ha => exact .app hf' (.erased (H ha))
      | value hfn hd harg hv =>
        have hst := Strict.strictAt hs hfn hd
        rw [hst] at harg
        cases harg with | strict ha => exact .app hf' (.value hfn hd (hst ▸ .strict (H ha)) hv)
      | const hfn hd harg hc =>
        have hst := Strict.strictAt hs hfn hd
        rw [hst] at harg
        cases harg with | strict ha => exact .app hf' (.const hfn hd (hst ▸ .strict (H ha)) hc)
  | letE => cases h with | letE h₁ h₂ => exact .letE (H h₁) h₂
  | proj =>
    cases h with
    | projErased hs => exact .projErased (H hs)
    | proj hs hk hd hn hi => exact .proj (H hs) hk hd hn hi
  | mdata => cases h with | mdata h => exact .mdata (H h)

theorem ECtx.eval (hK : ECtx Δ K) (H : ∀ {w}, Eval Δ c w → Eval Δ r w) :
    ∀ {w}, Eval Δ (Ctx.plug K c) w → Eval Δ (Ctx.plug K r) w := by
  induction K generalizing r c with
  | nil => exact H
  | cons F K ih => exact ih (ECtx.tail hK) (EFrame.eval (hK F List.mem_cons_self) H)

theorem Steps.eval (h : Steps Δ e v) (hv : Value Δ v) : Eval Δ e v := by
  induction h with
  | refl => exact Value.eval hv
  | step hs _ ih => cases hs with | ctx hK hr => exact ECtx.eval hK (Red.eval hr) (ih hv)

theorem eval_iff_steps : Eval Δ e v ↔ Steps Δ e v ∧ Value Δ v :=
  ⟨fun h => ⟨Eval.steps h, Eval.value h⟩, fun ⟨h, hv⟩ => Steps.eval h hv⟩

end OpSem.Contextual
