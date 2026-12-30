import OpSem.Machine.Steps
import OpSem.Machine.Run

namespace OpSem

section
variable {S V : Type} {R : S → S → Prop} {F : S → Prop}

/-- `Runs R F n k s r`: `r` is the outcome of `s` with the bound `n`, where `k v` is the state that
returns `v`. If `r` is `timeout`, then `s` makes at least `n` steps. -/
def Runs (R : S → S → Prop) (F : S → Prop) (n : Nat) (k : V → S) (s : S) : Run V → Prop
  | .ok v => Steps R s (k v)
  | .stuck => ∃ t, Steps R s t ∧ Stuck R F t
  | .timeout => ∃ m t, n ≤ m ∧ StepsN R m s t

theorem Runs.trans (h : Steps R s t) (h' : Runs R F n k t r) : Runs R F n k s r := by
  obtain ⟨i, h⟩ := h
  match r, h' with
  | .ok _, ⟨_, h'⟩ => exact ⟨_, h.trans h'⟩
  | .stuck, ⟨_, ⟨_, h'⟩, hs⟩ => exact ⟨_, ⟨_, h.trans h'⟩, hs⟩
  | .timeout, ⟨_, _, hn, h'⟩ => exact ⟨_, _, by omega, h.trans h'⟩

theorem Runs.step (h : R s t) (h' : Runs R F n k t r) : Runs R F (n + 1) k s r := by
  match r, h' with
  | .ok _, ⟨_, h'⟩ => exact ⟨_, .head h h'⟩
  | .stuck, ⟨_, ⟨_, h'⟩, hs⟩ => exact ⟨_, ⟨_, .head h h'⟩, hs⟩
  | .timeout, ⟨_, _, hn, h'⟩ => exact ⟨_, _, by omega, .head h h'⟩

theorem Runs.bind {f : V → Run W} (h : Runs R F n k s x) (h' : ∀ v, Runs R F n k' (k v) (f v)) :
    Runs R F n k' s (x >>= f) := by
  match x, h with
  | .ok v, h => exact .trans h (h' v)
  | .stuck, h => exact h
  | .timeout, h => exact h

theorem Runs.zero : Runs R F 0 k s .timeout := ⟨0, s, Nat.le_refl _, .refl⟩
theorem Runs.ret : Runs R F n k (k v) (.ok v) := ⟨0, .refl⟩
theorem Runs.stuck (h : ¬ F s) (h' : ∀ t, ¬ R s t) : Runs R F n k s .stuck := ⟨s, ⟨0, .refl⟩, h, h'⟩

variable {k : V → S} (det : ∀ {s t u : S}, R s t → R s u → t = u) (hF : ∀ {s t : S}, F s → ¬ R s t) (hk : ∀ v, F (k v))
include det hF hk

theorem Runs.ok_iff (inj : ∀ {v w}, k v = k w → v = w) {r : Nat → Run V} (h : ∀ n, Runs R F n k s (r n)) :
    Steps R s (k v) ↔ ∃ n, r n = .ok v := by
  refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, ?_⟩, fun ⟨n, e⟩ => by simpa [e, Runs] using h n⟩
  have := h (n + 1)
  match e : r (n + 1), this with
  | .ok w, h => obtain ⟨_, h⟩ := h; rw [inj (StepsN.eq (R := R) det h hn (fun _ => hF (hk _)) fun _ => hF (hk _))]
  | .stuck, h =>
    obtain ⟨_, ⟨_, h⟩, h₁, h₂⟩ := h
    cases StepsN.eq (R := R) det h hn h₂ fun _ => hF (hk _)
    exact absurd (hk _) h₁
  | .timeout, h => obtain ⟨_, _, h₁, h⟩ := h; have := (StepsN.le (R := R) det h hn fun _ => hF (hk _)).1; omega

theorem Runs.safe_iff {r : Nat → Run V} (h : ∀ n, Runs R F n k s (r n)) :
    Safe R F s ↔ ∀ n, r n ≠ .stuck := by
  constructor
  · intro hs n e
    have := h n; rw [e] at this
    obtain ⟨t, ht, h⟩ := this
    exact hs t ht h
  · rintro hs t ⟨n, hn⟩ ⟨h₁, h₂⟩
    have := h (n + 1)
    match e : r (n + 1), this with
    | .ok w, h =>
      obtain ⟨_, h⟩ := h
      cases StepsN.eq (R := R) det h hn (fun _ => hF (hk _)) h₂
      exact h₁ (hk _)
    | .stuck, _ => exact hs _ e
    | .timeout, h => obtain ⟨_, _, h₃, h⟩ := h; have := (StepsN.le (R := R) det h hn h₂).1; omega
end

end OpSem
