namespace OpSem

inductive Star (r : α → α → Prop) : α → α → Prop
  | refl : Star r a a
  | step : r a b → Star r b c → Star r a c

theorem Star.single (h : r a b) : Star r a b := .step h .refl

theorem Star.trans : Star r a b → Star r b c → Star r a c
  | .refl, h => h
  | .step h₁ h₂, h => .step h₁ (h₂.trans h)

theorem Star.map (f : α → β) (hf : ∀ {a b}, r a b → s (f a) (f b)) :
    Star r a b → Star s (f a) (f b)
  | .refl => .refl
  | .step h₁ h₂ => .step (hf h₁) (h₂.map f hf)

end OpSem
