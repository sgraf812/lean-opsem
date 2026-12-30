/-
`RelatesInSteps`, `Reducible`, `Normal` and their lemmas are from cslib
(`Cslib.Foundations.Relation.{Defs,RelatesInSteps}`), Copyright (c) 2025 Bolton Bailey,
Fabrizio Montesi and Thomas Waring, Apache 2.0 license.
-/
module

public section

namespace Relation
variable {α : Type u} {r : α → α → Prop} {a b c : α} {n m : Nat}

/-- `RelatesInSteps r a b n`: `n` steps of `r` lead from `a` to `b`. -/
inductive RelatesInSteps (r : α → α → Prop) : α → α → Nat → Prop
  | refl (a : α) : RelatesInSteps r a a 0
  | tail (t t' t'' : α) (n : Nat) (h₁ : RelatesInSteps r t t' n) (h₂ : r t' t'') :
      RelatesInSteps r t t'' (n + 1)

/-- An element is reducible with respect to a relation if there is a value it is related to. -/
@[expose] def Reducible (r : α → α → Prop) (x : α) : Prop := ∃ y, r x y

/-- An element is normal if it is not reducible. -/
@[expose] def Normal (r : α → α → Prop) (x : α) : Prop := ¬ Reducible r x

theorem Normal.not_rel (h : Normal r a) (h' : r a b) : False := h ⟨b, h'⟩

theorem RelatesInSteps.head (h : r a b) (h' : RelatesInSteps r b c n) : RelatesInSteps r a c (n + 1) := by
  induction h' with
  | refl => exact .tail _ _ _ _ (.refl _) h
  | tail _ _ _ _ h₂ ih => exact .tail _ _ _ _ ih h₂

theorem RelatesInSteps.trans (h : RelatesInSteps r a b n) (h' : RelatesInSteps r b c m) :
    RelatesInSteps r a c (n + m) := by
  induction h' with
  | refl => exact h
  | tail _ _ _ _ h₂ ih => exact .tail _ _ _ _ ih h₂

theorem RelatesInSteps.zero (h : RelatesInSteps r a b 0) : a = b := by cases h; rfl

theorem RelatesInSteps.succ' (h : RelatesInSteps r a b (n + 1)) : ∃ c, r a c ∧ RelatesInSteps r c b n := by
  induction n generalizing b with
  | zero => cases h with | tail _ _ _ h₁ h₂ => cases h₁.zero; exact ⟨_, h₂, .refl _⟩
  | succ n ih =>
    cases h with | tail _ _ _ h₁ h₂ =>
    obtain ⟨c, hc, h⟩ := ih h₁
    exact ⟨c, hc, .tail _ _ _ _ h h₂⟩

/-- Proves that an element is normal, or that it is normal iff a condition holds, by the inversion of
the inductive relation `r`. -/
macro "normal_by_cases " r:ident : tactic => `(tactic| (
  try simp only [Option.eq_none_iff_forall_ne_some]
  first
  | (rintro ⟨_, h⟩; grind [cases $r])
  | (constructor <;> intro h; grind; rintro ⟨_, h⟩; grind [cases $r])))

/-- Some number of steps of `r` leads from `a` to `b`. -/
@[expose] def Steps (r : α → α → Prop) (a b : α) : Prop := ∃ n, RelatesInSteps r a b n

/-- Each element has at most one successor. -/
@[expose] def Deterministic (r : α → α → Prop) : Prop := ∀ ⦃a b c⦄, r a b → r a c → b = c

theorem RelatesInSteps.le_normal (det : Deterministic r) (h : RelatesInSteps r a b m)
    (h' : RelatesInSteps r a c n) (hc : Normal r c) : m ≤ n ∧ RelatesInSteps r b c (n - m) := by
  induction m generalizing a n with
  | zero => cases h.zero; exact ⟨Nat.zero_le _, h'⟩
  | succ m ih =>
    obtain ⟨d, hd, h⟩ := h.succ'
    cases n with
    | zero => cases h'.zero; exact absurd ⟨_, hd⟩ hc
    | succ n =>
      obtain ⟨d', hd', h'⟩ := h'.succ'
      cases det hd hd'
      have := ih h h'
      exact ⟨by omega, by rw [Nat.add_sub_add_right]; exact this.2⟩

theorem RelatesInSteps.eq_normal (det : Deterministic r) (h : RelatesInSteps r a b m)
    (h' : RelatesInSteps r a c n) (hb : Normal r b) (hc : Normal r c) : b = c := by
  cases e : n - m with
  | zero => exact (e ▸ (h.le_normal det h' hc).2).zero
  | succ => exact absurd (let ⟨d, hd, _⟩ := (e ▸ (h.le_normal det h' hc).2).succ'; ⟨d, hd⟩) hb

end Relation
