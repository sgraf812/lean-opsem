module

public import OpSem.Relation.Safe
public import OpSem.Run
import all OpSem.Run

public section

namespace OpSem
open Relation

variable {S : Type u} {V α : Type v} {K : Type w} {r : S → S → Prop} {final : S → Bool} {ret : V → K → S}
  {n : Nat} {κ κ' : K} {s t : S} {x : Run V}

/-- `Runs r final ret n κ s x`: `x` is the outcome of `s` with the bound `n`, where `ret v κ` is the
state that returns `v` to the stack `κ`. If `x` is `timeout`, then `s` makes at least `n` steps.
This is a step-indexed logical relation with equality on values: `step` closes it under expansion,
and `bind` composes it along the stack. -/
def Runs (r : S → S → Prop) (final : S → Bool) (ret : V → K → S) (n : Nat) (κ : K) (s : S) : Run V → Prop
  | .ok v => Steps r s (ret v κ)
  | .stuck => ∃ t, Steps r s t ∧ Stuck r final t
  | .timeout => ∃ m t, n ≤ m ∧ RelatesInSteps r s t m

namespace Runs

@[grind .] theorem zero : Runs r final ret 0 κ s .timeout := ⟨0, s, Nat.le_refl _, .refl _⟩
@[grind .] theorem ok : Runs r final ret n κ (ret v κ) (.ok v) := ⟨0, .refl _⟩
theorem stuck (h : Normal r s) (h' : final s = false) : Runs r final ret n κ s .stuck := ⟨s, ⟨0, .refl _⟩, h, h'⟩
grind_pattern stuck => Runs r final ret n κ s .stuck

theorem trans (h : Steps r s t) (h' : Runs r final ret n κ t x) : Runs r final ret n κ s x := by
  obtain ⟨i, h⟩ := h
  match x, h' with
  | .ok _, ⟨_, h'⟩ => exact ⟨_, h.trans h'⟩
  | .stuck, ⟨_, ⟨_, h'⟩, hs⟩ => exact ⟨_, ⟨_, h.trans h'⟩, hs⟩
  | .timeout, ⟨_, _, hn, h'⟩ => exact ⟨_, _, by omega, h.trans h'⟩

/-- A step that does not use the bound. -/
theorem silent (h : r s t) (h' : Runs r final ret n κ t x) : Runs r final ret n κ s x :=
  trans ⟨1, .head h (.refl _)⟩ h'

theorem step (h : r s t) (h' : Runs r final ret n κ t x) : Runs r final ret (n + 1) κ s x := by
  match x, h' with
  | .ok _, ⟨_, h'⟩ => exact ⟨_, .head h h'⟩
  | .stuck, ⟨_, ⟨_, h'⟩, hs⟩ => exact ⟨_, ⟨_, .head h h'⟩, hs⟩
  | .timeout, ⟨_, _, hn, h'⟩ => exact ⟨_, _, by omega, .head h h'⟩

theorem bind {f : V → Run V} (h : Runs r final ret n κ' s x)
    (h' : ∀ v, x = .ok v → Runs r final ret n κ (ret v κ') (f v)) : Runs r final ret n κ s (x >>= f) := by
  match x, h with
  | .ok v, h => simpa using trans h (h' v rfl)
  | .stuck, h => rw [Run.stuck_bind]; exact h
  | .timeout, h => rw [Run.timeout_bind]; exact h
grind_pattern bind => Runs r final ret n κ' s x, Runs r final ret n κ s (x >>= f)

/-- A lookup that fails makes the state stuck. -/
theorem lift_bind {o : Option α} {f : α → Run V} (hs : final s = false) (h : o = none → Normal r s)
    (h' : ∀ a, o = some a → Runs r final ret n κ s (f a)) : Runs r final ret n κ s (monadLift o >>= f) := by
  cases o with
  | some a => exact h' a rfl
  | none => exact stuck (h rfl) hs
grind_pattern lift_bind => Runs r final ret n κ s (monadLift o >>= f)

theorem lift {o : Option V} (hs : final s = false) (h : o = none → Normal r s)
    (h' : ∀ v, o = some v → Runs r final ret n κ s (.ok v)) : Runs r final ret n κ s (monadLift o) := by
  cases o with
  | some a => exact h' a rfl
  | none => exact stuck (h rfl) hs
grind_pattern lift => Runs r final ret n κ s (monadLift o)

variable (det : Deterministic r) (hf : ∀ {s}, final s → Normal r s) (hk : ∀ v, final (ret v κ))
include det hf hk

theorem ok_iff (inj : ∀ {v w}, ret v κ = ret w κ → v = w) {x : Nat → Run V}
    (h : ∀ n, Runs r final ret n κ s (x n)) : Steps r s (ret v κ) ↔ ∃ n, x n = .ok v := by
  refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, ?_⟩, fun ⟨n, e⟩ => by simpa [e, Runs] using h n⟩
  have := h (n + 1)
  match e : x (n + 1), this with
  | .ok w, ⟨_, h⟩ => rw [inj (h.eq_normal det hn (hf (hk _)) (hf (hk _)))]
  | .stuck, ⟨_, ⟨_, h⟩, h₁, h₂⟩ => cases h.eq_normal det hn h₁ (hf (hk _)); simp [hk] at h₂
  | .timeout, ⟨_, _, h₁, h⟩ => have := (h.le_normal det hn (hf (hk _))).1; omega

theorem safe_iff {x : Nat → Run V} (h : ∀ n, Runs r final ret n κ s (x n)) :
    Safe r final s ↔ ∀ n, x n ≠ .stuck := by
  constructor
  · intro hs n e
    have := h n; rw [e] at this
    obtain ⟨t, ht, h⟩ := this
    exact hs t ht h
  · rintro hs t ⟨n, hn⟩ ⟨h₁, h₂⟩
    have := h (n + 1)
    match e : x (n + 1), this with
    | .ok w, ⟨_, h⟩ => cases h.eq_normal det hn (hf (hk _)) h₁; simp [hk] at h₂
    | .stuck, _ => exact hs _ e
    | .timeout, ⟨_, _, h₃, h⟩ => have := (h.le_normal det hn h₁).1; omega

end Runs

end OpSem
