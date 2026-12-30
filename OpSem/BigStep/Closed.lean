import OpSem.BigStep.Rel
import OpSem.Syntax.Closed
open Lean

namespace OpSem

variable {Δ : Name → Option CDecl}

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
  | _, _, .proj h _ _ _ hi, hc => (Eval.closed hC h hc).args _ (List.mem_of_getElem? hi)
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

end OpSem
