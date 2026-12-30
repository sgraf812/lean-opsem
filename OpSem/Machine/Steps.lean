import Init

namespace OpSem

/-- `StepsN R n s t`: `n` steps of `R` lead from `s` to `t`. -/
inductive StepsN (R : S → S → Prop) : Nat → S → S → Prop where
  | refl : StepsN R 0 s s
  | head : R s t → StepsN R n t u → StepsN R (n + 1) s u

def Steps (R : S → S → Prop) (s t : S) : Prop := ∃ n, StepsN R n s t

theorem StepsN.trans {R : S → S → Prop} (h : StepsN R m s t) (h' : StepsN R n t u) : StepsN R (m + n) s u := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | head h _ ih => rw [Nat.add_right_comm]; exact .head h (ih h')

theorem StepsN.le {R : S → S → Prop} (det : ∀ {s t u : S}, R s t → R s u → t = u) (h : StepsN R m s t) (h' : StepsN R n s u)
    (hu : ∀ v, ¬ R u v) : m ≤ n ∧ StepsN R (n - m) t u := by
  induction h generalizing n with
  | refl => exact ⟨Nat.zero_le _, h'⟩
  | head h _ ih =>
    cases h' with
    | refl => exact absurd h (hu _)
    | head h₁ h₂ =>
      cases det h h₁
      have := ih h₂
      exact ⟨by omega, by rw [Nat.add_sub_add_right]; exact this.2⟩

theorem StepsN.eq {R : S → S → Prop} (det : ∀ {s t u : S}, R s t → R s u → t = u) (h : StepsN R m s t) (h' : StepsN R n s u)
    (ht : ∀ v, ¬ R t v) (hu : ∀ v, ¬ R u v) : t = u := by
  match n - m, (StepsN.le (R := R) det h h' hu).2 with
  | 0, .refl => rfl
  | _ + 1, .head h _ => exact absurd h (ht _)

/-- `s` makes infinitely many steps. -/
coinductive Diverges (R : S → S → Prop) : S → Prop
  | step : R s t → Diverges R t → Diverges R s

theorem diverges_iff {R : S → S → Prop} (det : ∀ {s t u : S}, R s t → R s u → t = u) :
    Diverges R s ↔ ∀ n, ∃ t, StepsN R n s t := by
  constructor
  · intro h n
    induction n generalizing s with
    | zero => exact ⟨s, .refl⟩
    | succ n ih => cases h with | step h h' => exact (ih h').imp fun _ => .head h
  · intro h
    refine Diverges.coinduct R (fun s => ∀ n, ∃ t, StepsN R n s t) (fun s h => ?_) s h
    obtain ⟨_, h₀⟩ := h 1
    cases h₀ with | head h₁ _ =>
    refine ⟨_, h₁, fun n => ?_⟩
    obtain ⟨u, h₀⟩ := h (n + 1)
    cases h₀ with | head h₂ h₃ =>
    cases det h₁ h₂
    exact ⟨u, h₃⟩

/-- A state that is not in `F` and has no next state. -/
def Stuck (R : S → S → Prop) (F : S → Prop) (s : S) : Prop := ¬ F s ∧ ∀ t, ¬ R s t

/-- No run from `s` reaches a stuck state. -/
def Safe (R : S → S → Prop) (F : S → Prop) (s : S) : Prop := ∀ t, Steps R s t → ¬ Stuck R F t

theorem safe_iff_final_or_diverges {R : S → S → Prop} {F : S → Prop}
    (det : ∀ {s t u : S}, R s t → R s u → t = u) (hF : ∀ {s t : S}, F s → ¬ R s t) :
    Safe R F s ↔ (∃ t, F t ∧ Steps R s t) ∨ Diverges R s := by
  rw [diverges_iff (R := R) det]
  constructor
  · intro hs
    refine Classical.or_iff_not_imp_left.2 fun hv n => ?_
    induction n with
    | zero => exact ⟨_, .refl⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      have : ∃ u, R t u := Classical.byContradiction fun h =>
        hs t ⟨n, ht⟩ ⟨fun hf => hv ⟨t, hf, n, ht⟩, fun u hu => h ⟨u, hu⟩⟩
      exact this.imp fun _ h => ht.trans (.head h .refl)
  · rintro (⟨v, hf, m, hv⟩ | hd) t ⟨n, ht⟩ ⟨h₁, h₂⟩
    · cases StepsN.eq (R := R) det hv ht (fun _ => hF hf) h₂
      exact h₁ hf
    · obtain ⟨u, hu⟩ := hd (n + 1)
      have := (StepsN.le (R := R) det hu ht h₂).1
      omega

end OpSem
