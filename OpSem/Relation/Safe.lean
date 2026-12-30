module

public import OpSem.Relation.Steps

public section

namespace Relation
variable {α : Type u} {r : α → α → Prop} {final : α → Bool}

/-- An element that is normal and not final. -/
@[expose] def Stuck (r : α → α → Prop) (final : α → Bool) (a : α) : Prop := Normal r a ∧ final a = false

/-- No sequence of steps from `a` leads to a stuck element. -/
@[expose] def Safe (r : α → α → Prop) (final : α → Bool) (a : α) : Prop := ∀ b, Steps r a b → ¬ Stuck r final b

/-- There is an infinite sequence of steps from `a`. -/
coinductive Diverges (r : α → α → Prop) : α → Prop
  | step : r a b → Diverges r b → Diverges r a

variable {a : α}

theorem diverges_iff (det : Deterministic r) : Diverges r a ↔ ∀ n, ∃ b, RelatesInSteps r a b n := by
  constructor
  · intro h n
    induction n generalizing a with
    | zero => exact ⟨a, .refl _⟩
    | succ n ih => cases h with | step h h' => exact (ih h').imp fun _ => .head h
  · intro h
    refine Diverges.coinduct r (fun a => ∀ n, ∃ b, RelatesInSteps r a b n) (fun a h => ?_) a h
    obtain ⟨_, h₀⟩ := h 1
    obtain ⟨b, h₁, _⟩ := h₀.succ'
    refine ⟨b, h₁, fun n => ?_⟩
    obtain ⟨c, h₀⟩ := h (n + 1)
    obtain ⟨b', h₂, h₃⟩ := h₀.succ'
    cases det h₁ h₂
    exact ⟨c, h₃⟩

theorem safe_iff_final_or_diverges (det : Deterministic r) (hf : ∀ {a}, final a → Normal r a) :
    Safe r final a ↔ (∃ b, final b ∧ Steps r a b) ∨ Diverges r a := by
  rw [diverges_iff det]
  constructor
  · intro hs
    refine Classical.or_iff_not_imp_left.2 fun hv n => ?_
    induction n with
    | zero => exact ⟨_, .refl _⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      have : Reducible r b := Classical.byContradiction fun h =>
        hs b ⟨n, hb⟩ ⟨h, by simpa using fun hf => hv ⟨b, hf, n, hb⟩⟩
      exact this.imp fun _ => .tail _ _ _ _ hb
  · rintro (⟨c, hc, m, hm⟩ | hd) b ⟨n, hb⟩ ⟨h₁, h₂⟩
    · cases hm.eq_normal det hb (hf hc) h₁
      simp [h₂] at hc
    · obtain ⟨c, h⟩ := hd (n + 1)
      have := (h.le_normal det hb h₁).1
      omega

end Relation
