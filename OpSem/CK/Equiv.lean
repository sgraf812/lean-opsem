import OpSem.CK.Step
import OpSem.Contextual.Equiv
open Lean

namespace OpSem.CK

open Contextual (Red ECtx EFrame Ready)

def Inv (Δ : Name → Option CDecl) : State → Prop
  | .ev _ K => ECtx Δ K
  | .ret v K => Value Δ v ∧ ECtx Δ K

variable {Δ : Name → Option CDecl}

theorem Step.sim (h : Step Δ s s') (hs : Inv Δ s) :
    Inv Δ s' ∧ (s.expr = s'.expr ∨ Contextual.Step Δ s.expr s'.expr) := by
  cases h with
  | app => exact ⟨ECtx.cons .appL hs, .inl rfl⟩
  | letE => exact ⟨ECtx.cons .letE hs, .inl rfl⟩
  | proj => exact ⟨ECtx.cons .proj hs, .inl rfl⟩
  | mdata => exact ⟨ECtx.cons .mdata hs, .inl rfl⟩
  | erased => exact ⟨⟨.erased, hs⟩, .inl rfl⟩
  | lit => exact ⟨⟨.lit, hs⟩, .inl rfl⟩
  | lam => exact ⟨⟨.lam, hs⟩, .inl rfl⟩
  | constValue hd hv => exact ⟨⟨.const hd hv, hs⟩, .inl rfl⟩
  | sort => exact ⟨⟨.sort, hs⟩, .inl rfl⟩
  | forallE => exact ⟨⟨.forallE, hs⟩, .inl rfl⟩
  | constRed hr => exact ⟨hs, .inr (.ctx hs hr)⟩
  | arg hst => exact ⟨ECtx.cons (.appR hs.1 hst) (ECtx.tail hs.2), .inl rfl⟩
  | lazyRed _ hr => exact ⟨ECtx.tail hs.2, .inr (.ctx (ECtx.tail hs.2) hr)⟩
  | lazyVal _ hv => exact ⟨⟨hv, ECtx.tail hs.2⟩, .inl rfl⟩
  | red _ hr => exact ⟨ECtx.tail hs.2, .inr (.ctx (ECtx.tail hs.2) hr)⟩
  | val _ hv => exact ⟨⟨hv, ECtx.tail hs.2⟩, .inl rfl⟩

theorem Steps.sim (h : Steps Δ s s') (hs : Inv Δ s) :
    Contextual.Steps Δ s.expr s'.expr ∧ Inv Δ s' := by
  induction h with
  | refl => exact ⟨.refl, hs⟩
  | step h _ ih =>
    obtain ⟨hs', hst⟩ := Step.sim h hs
    obtain ⟨hr, hinv⟩ := ih hs'
    rcases hst with he | hst
    · exact ⟨he ▸ hr, hinv⟩
    · exact ⟨.step hst hr, hinv⟩

theorem Strict.not_of (hfn : f.getAppFn = .const c us) (hd : Δ c = some d)
    (hs : d.strictAt (Model.getAppArgs f).length = false) : ¬ Strict Δ f := by
  intro h
  rw [Strict.strictAt h hfn hd] at hs
  cases hs

theorem Value.ck (h : Value Δ v) : Steps Δ (.ev v K) (.ret v K) := by
  induction h generalizing K with
  | erased => exact .single .erased
  | lit => exact .single .lit
  | lam => exact .single .lam
  | sort => exact .single .sort
  | forallE => exact .single .forallE
  | const hd hv => exact .single (.constValue hd hv)
  | @app f c us d a hf hfn hd hv ha ihf iha =>
    have hval : Value Δ (.app f a) := .app hf hfn hd hv ha
    refine .step .app (Star.trans ihf ?_)
    cases hs : d.strictAt (Model.getAppArgs f).length with
    | true =>
      exact .step (.arg (.const hfn hd hs))
        (Star.trans (iha hs) (.single (.val (fun _ h => nomatch h) hval)))
    | false => exact .single (.lazyVal (Strict.not_of hfn hd hs) hval)

theorem Arg.lazy_eq (h : Arg Δ false a a') : a' = a := by cases h; rfl

mutual
theorem Eval.ck : ∀ {e v}, Eval Δ e v → ∀ {K}, Steps Δ (.ev e K) (.ret v K)
  | _, _, .erased, _ => .single .erased
  | _, _, .lit, _ => .single .lit
  | _, _, .sort, _ => .single .sort
  | _, _, .forallE, _ => .single .forallE
  | _, _, .lam, _ => .single .lam
  | _, _, .mdata h, _ =>
    .step .mdata (Star.trans (Eval.ck h)
      (.step (.red (fun _ h => nomatch h) (.mdata (Contextual.Eval.value h)))
        (Value.ck (Contextual.Eval.value h))))
  | _, _, .letE h hb, _ =>
    .step .letE (Star.trans (Eval.ck h)
      (.step (.red (fun _ h => nomatch h) (.zeta (Contextual.Eval.value h))) (Eval.ck hb)))
  | _, _, .constErased hd, _ => .step (.constRed (.constErased hd)) (.single .erased)
  | _, _, .constValue hd hv, _ => .single (.constValue hd hv)
  | _, _, .const hd hc, _ => Call.ck hc (.const hd) (fun hx => .single (.constRed hx))
  | _, _, .app hf ha, _ =>
    .step .app (Star.trans (Eval.ck hf) (Apply.ck ha (Contextual.Eval.value hf)))
  | _, _, .projErased hs, _ =>
    .step .proj (Star.trans (Eval.ck hs)
      (.step (.red (fun _ h => nomatch h) .projErased) (.single .erased)))
  | _, _, .proj hs hk hd hn hi, _ =>
    .step .proj (Star.trans (Eval.ck hs)
      (.step (.red (fun _ h => nomatch h) (.proj (Contextual.Eval.value hs) hk hd hn hi))
        (Value.ck (Value.arg (Contextual.Eval.value hs) hk hd hi rfl))))
termination_by structural _ _ h => h

theorem Apply.ck : ∀ {f a v}, Apply Δ f a v → Value Δ f → ∀ {K},
    Steps Δ (.ret f (.appL a :: K)) (.ret v K)
  | _, _, _, .beta ha hb, _, _ =>
    .step (.arg .lam) (Star.trans (Eval.ck ha)
      (.step (.red (fun _ h => nomatch h) (.beta (Contextual.Eval.value ha))) (Eval.ck hb)))
  | _, _, _, .erased ha, _, _ =>
    .step (.arg .erased) (Star.trans (Eval.ck ha)
      (.step (.red (fun _ h => nomatch h) (.erasedApp (Contextual.Eval.value ha))) (.single .erased)))
  | _, _, _, .value hfn hd harg hv, hf, _ => by
    have hval := Value.app hf hfn hd hv (Contextual.Arg.value harg)
    cases hs : CDecl.strictAt _ (Model.getAppArgs _).length with
    | true =>
      exact .step (.arg (.const hfn hd hs))
        (Star.trans (Arg.ck harg hs) (.single (.val (fun _ h => nomatch h) hval)))
    | false =>
      have he : _ = _ := Arg.lazy_eq (hs ▸ harg)
      rw [he] at hval ⊢
      exact .single (.lazyVal (Strict.not_of hfn hd hs) hval)
  | _, _, _, .const hfn hd harg hc, hf, _ => by
    have hr := Ready.app hf hfn hd (Contextual.Arg.value harg)
    cases hs : CDecl.strictAt _ (Model.getAppArgs _).length with
    | true =>
      exact .step (.arg (.const hfn hd hs)) (Star.trans (Arg.ck harg hs)
        (Call.ck hc hr (fun hx => .single (.red (fun _ h => nomatch h) hx))))
    | false =>
      have hns := Strict.not_of hfn hd hs
      have he : _ = _ := Arg.lazy_eq (hs ▸ harg)
      rw [← he]
      exact Call.ck hc hr (fun hx => .single (.lazyRed hns (he ▸ hx)))
termination_by structural _ _ _ h => h

theorem Arg.ck : ∀ {s a a'}, Arg Δ s a a' → s = true → ∀ {K}, Steps Δ (.ev a K) (.ret a' K)
  | _, _, _, .strict h, _, _ => Eval.ck h
  | _, _, _, .lazy, h, _ => nomatch h
termination_by structural _ _ _ h => h

theorem Call.ck : ∀ {d e v}, Call Δ d e v → Ready Δ d e → ∀ {K s},
    (∀ {x}, Red Δ e x → Steps Δ s (.ev x K)) → Steps Δ s (.ret v K)
  | _, _, _, .delta hd he, hr, _, _, hred => Star.trans (hred (.delta hr hd)) (Eval.ck he)
  | _, _, _, .iota hd he, hr, _, _, hred => Star.trans (hred (.iota hr hd)) (Eval.ck he)
termination_by structural _ _ _ h => h
end

theorem Steps.eval (h : Steps Δ (.ev e []) (.ret v [])) : Eval Δ e v := by
  obtain ⟨hs, hinv⟩ := Steps.sim h ECtx.nil
  exact Contextual.Steps.eval hs hinv.1

theorem eval_iff_ck : Eval Δ e v ↔ Steps Δ (.ev e []) (.ret v []) :=
  ⟨fun h => Eval.ck h, Steps.eval⟩

end OpSem.CK
