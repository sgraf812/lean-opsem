import OpSem.Erasure.Er
open Lean

namespace OpSem

section Check


def isErased : Expr → Bool
  | .mvar ⟨.anonymous⟩ => true
  | _ => false

theorem isErased_sound (h : isErased e = true) : e = ◾ := by
  unfold isErased at h
  split at h
  · rfl
  · cases h

def erCheck (e e' : Expr) : Bool :=
  if isErased e' then true else
  match e, e' with
  | .bvar i, .bvar j => decide (i = j)
  | .fvar x, .fvar y => decide (x = y)
  | .mvar x, .mvar y => decide (x = y)
  | .sort u, .sort v => decide (u = v)
  | .const c us, .const d vs => decide (c = d ∧ us = vs)
  | .lit l, .lit l' => decide (l = l')
  | .app f a, .app f' a' => erCheck f f' && erCheck a a'
  | .lam n t b bi, .lam n' t' b' bi' =>
    decide (n = n' ∧ bi = bi') && erCheck t t' && erCheck b b'
  | .forallE n t b bi, .forallE n' t' b' bi' =>
    decide (n = n' ∧ bi = bi') && erCheck t t' && erCheck b b'
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
    decide (n = n' ∧ nd = nd') && erCheck t t' && erCheck v v' && erCheck b b'
  | .mdata _ e, .mdata _ e' => erCheck e e'
  | .proj S i e, .proj S' i' e' => decide (S = S' ∧ i = i') && erCheck e e'
  | _, _ => false

theorem erCheck_sound (h : erCheck e e' = true) : Er e e' := by
  induction e generalizing e' with
  | app f a ihf iha =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      exact .app (ihf h.1) (iha h.2)
  | lam n t b bi iht ihb =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
      exact .lam (iht h₁) (ihb h₂)
  | forallE n t b bi iht ihb =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
      exact .forallE (iht h₁) (ihb h₂)
  | letE n t v b nd iht ihv ihb =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩, h₃⟩ := h
      exact .letE (iht h₁) (ihv h₂) (ihb h₃)
  | mdata m e ih =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      exact .mdata (ih h)
  | proj S i e ih =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact .proj (ih h)
  | _ =>
    unfold erCheck at h
    split at h
    · exact isErased_sound ‹_› ▸ Er.erased
    · cases e' <;> simp at h
      all_goals first
        | (subst h; first | exact .bvar | exact .fvar | exact .mvar | exact .sort | exact .lit)
        | (obtain ⟨rfl, rfl⟩ := h; exact .const)

def CDecl.withBody : CDecl → Expr → CDecl
  | .defn ps n _, v' => .defn ps n v'
  | d, _ => d

def CDecl.check : CDecl → Expr → Bool
  | .defn _ _ v, v' => erCheck v v'
  | _, _ => true

def CDecl.PrimOK : CDecl → Prop
  | .prim _ run => PrimEr run
  | _ => True

theorem ErD.of_check (hc : d.check b = true) (hp : d.PrimOK) : ErD d (d.withBody b) := by
  cases d with
  | erased => exact .erased
  | neutral => exact .neutral
  | defn ps n v =>
    simp only [CDecl.check] at hc
    exact .defn fun _ => (erCheck_sound hc).instantiateLevelParams
  | ctor => exact .ctor
  | cases => exact .cases
  | prim n run => exact .prim hp

theorem ErΔ.of_check (m : Name → Option (CDecl × Expr))
    (hc : ∀ c d b, m c = some (d, b) → d.check b = true)
    (hp : ∀ c d b, m c = some (d, b) → d.PrimOK) :
    ErΔ (fun c => (m c).map Prod.fst) (fun c => (m c).map fun p => p.1.withBody p.2) := by
  intro c d d' h h'
  cases hm : m c with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨d₀, b⟩ := p
    simp only [hm, Option.map_some, Option.some.injEq] at h h'
    subst h h'
    exact ErD.of_check (hc _ _ _ hm) (hp _ _ _ hm)

def litOf? : Expr → Option Literal
  | .lit l => some l
  | _ => none

def litOp (f : List Literal → Option Expr) (as : List Expr) : Option Expr :=
  as.mapM litOf? >>= f

theorem litOf?_er (h : Er a a') (h₁ : litOf? a = some l) (h₂ : litOf? a' = some l') : l = l' := by
  cases a <;> simp [litOf?] at h₁
  cases a' <;> simp [litOf?] at h₂
  subst h₁ h₂
  cases h; rfl

theorem mapM_litOf?_er (h : Ers as as') (h₁ : as.mapM litOf? = some ls)
    (h₂ : as'.mapM litOf? = some ls') : ls = ls' := by
  induction h generalizing ls ls' with
  | nil => simp at h₁ h₂; subst h₁ h₂; rfl
  | cons ha _ ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁ h₂
    obtain ⟨l, hl, ls₁, hls, rfl⟩ := h₁
    obtain ⟨l', hl', ls₁', hls', rfl⟩ := h₂
    rw [litOf?_er ha hl hl', ih hls hls']

theorem litOp_agree (hs : Ers as as') (h : litOp f as = some v) (h' : litOp f as' = some v') :
    Er v v' := by
  simp only [litOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h h'
  obtain ⟨ls, h₁, h₂⟩ := h
  obtain ⟨ls', h₁', h₂'⟩ := h'
  rw [mapM_litOf?_er hs h₁ h₁'] at h₂
  rw [h₂] at h₂'
  cases h₂'
  exact Er.refl _

theorem litOp_defined (hs : Ers as as') (h : litOp f as = some x) :
    (∃ x', litOp f as' = some x') ∨ ◾ ∈ as' := by
  have : ∀ {as as' ls}, Ers as as' → as.mapM litOf? = some ls → as'.mapM litOf? = some ls ∨ ◾ ∈ as' := by
    intro as as' ls hs h
    induction hs generalizing ls with
    | nil => exact .inl h
    | cons ha _ ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h ⊢
      obtain ⟨l, hl, ls, hls, rfl⟩ := h
      unfold litOf? at hl
      split at hl
      · cases hl
        rcases Er.lit_left ha with rfl | rfl
        · exact .inr (by simp)
        · rcases ih hls with h | h
          · exact .inl ⟨_, rfl, ls, h, rfl⟩
          · exact .inr (by simp [h])
      · cases hl
  simp only [litOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ls, h₁, h₂⟩ := h
  rcases this hs h₁ with h | h
  · exact .inl ⟨x, ls, h, h₂⟩
  · exact .inr h

theorem litOp_er : PrimEr (litOp f) := ⟨litOp_agree, litOp_defined⟩

theorem PrimEr.none : PrimEr fun _ => none := ⟨nofun, nofun⟩

end Check

end OpSem
