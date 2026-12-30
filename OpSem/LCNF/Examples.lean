import OpSem.LCNF.Sim
import OpSem.Examples.Programs
open Lean Lean.Compiler.LCNF OpSem.Examples

namespace OpSem.LCNF.Examples

def v (n : Nat) : FVarId := ⟨.num `v n⟩
def p (n : Nat) : Param .pure := ⟨v n, `x, .sort 0, false⟩
def l (n : Nat) (e : LetValue .pure) : LetDecl .pure := ⟨v n, `x, .sort 0, e⟩

/-- `match n with | Z => fun y => y | S m => fun y => m` -/
def pick (n : Expr) : Expr :=
  Model.mkAppN (c `N.casesOn) [◾, n, lam (.bvar 0), lam (lam (.bvar 1))]

def Δ : Name → Option CDecl
  | `Z => some (.ctor 0 0)
  | `S => some (.ctor 0 1)
  | `N.casesOn => some (.cases 0 0 [(`Z, 0), (`S, 1)])
  | `pick => some (.defn [] 2 (lam (lam (.app (pick (.bvar 1)) (.bvar 0)))))
  | _ => none

/-- `fun f y' := cases n | Z => (fun g y := y; g y') | S m => (fun g y := m; g y'); f y` -/
def pickCode : Code .pure :=
  .fun (.mk (v 3) `f #[p 4] (.sort 0)
      (.cases (.mk `N (.sort 0) (v 1) #[
        .alt `Z #[] (.fun (.mk (v 5) `g #[p 6] (.sort 0) (.return (v 6)))
          (.let (l 7 (.fvar (v 5) #[.fvar (v 4)])) (.return (v 7)))),
        .alt `S #[p 8] (.fun (.mk (v 5) `g #[p 6] (.sort 0) (.return (v 8)))
          (.let (l 7 (.fvar (v 5) #[.fvar (v 4)])) (.return (v 7))))])))
    (.let (l 9 (.fvar (v 3) #[.fvar (v 2)])) (.return (v 9)))

def Γ : Name → Option LDecl
  | `Z => some (.ctor 0 0)
  | `S => some (.ctor 0 1)
  | `pick => some (.code [v 1, v 2] pickCode)
  | _ => none

variable {R : Expr → Prop}

theorem pick_funs : FunValued Δ R 1 (pick (.bvar 1)) := by
  intro vs w _ h
  rw [pick, Model.instantiate_mkAppN] at h
  obtain ⟨vm, _, _, hr⟩ := Eval.cases_inv (Δ := Δ) (c := `N.casesOn)
    (pre := [◾]) (ms := [lam (.bvar 0), lam (lam (.bvar 1))]) rfl rfl (by decide) h
  rcases hr with ⟨hl, _⟩ | ⟨x, hi, hx, _⟩
  · simp at hl
  · refine ⟨?_, fun _ _ _ _ _ _ => trivial⟩
    have hargs : ∀ {ls as}, Model.getAppArgs (Model.mkAppN (.const `N.casesOn ls) as) = as := by
      simp [Model.getAppArgs_mkAppN, Model.getAppArgs]
    cases hi with
    | erased _ _ h => simp at h
    | lit _ _ h => simp at h
    | ctor h₁ h₂ h₃ hj hnf hsat hmin =>
      rename_i vm k _ j nf minor _
      rw [hargs] at hmin
      match j with
      | 0 =>
        cases hnf; cases hmin
        rw [List.drop_zero, List.eq_nil_of_length_eq_zero hsat] at hx
        cases hx; exact .lam
      | 1 =>
        cases hnf; cases hmin
        rw [List.drop_zero] at hx
        obtain ⟨a, ha⟩ : ∃ a, Model.getAppArgs vm = [a] := List.length_eq_one_iff.1 hsat
        rw [ha] at hx
        cases hx with
        | app hf ha =>
          cases hf
          cases ha with
          | beta _ hb => cases hb; exact .lam
          | value | const => simp_all [Expr.getAppFn]
      | j + 2 => simp at hnf

theorem pick_tr : TrCode Δ R [v 1, v 2] [.fvar (v 2), .fvar (v 1)]
    (.app (pick (.bvar 1)) (.bvar 0)) .ret pickCode := by
  refine .deliver (x := v 9) (.app (h := .fvar (v 3)) (as := [.fvar (v 2)]) (by simp [v])
    (.app (as := []) (.fvar (.casesFun (ps := #[p 4]) (by simp [v]) (by simp [Fresh, ids, p, v]) (by simp [ids])
      pick_funs ?_)) (.bvar rfl))) .ret
  refine .cases (np := 0) (ni := 0) (ks := [(`Z, 0), (`S, 1)]) (pre := [◾]) (major := .bvar 1)
    (minors := [lam (.bvar 0), lam (lam (.bvar 1))]) rfl rfl (.bvar rfl) ?_
  refine .cons rfl (by simp [Fresh, ids, p, v]) (.lam (ts := []) rfl ?_) (.cons rfl (by simp [Fresh, ids, p, v])
    (.lam (ts := [(`x, .sort 0, .default)]) rfl ?_) .nil)
  · exact .deliver (x := v 5) (.lam (ps := #[p 6]) (ts := [(`x, .sort 0, .default)]) (b := .bvar 0)
      (by simp [ids, p, v]) (by simp [Fresh, ids, p, v]) rfl (by simp) (.deliver (.bvar rfl) .ret)) .app
  · exact .deliver (x := v 5) (.lam (ps := #[p 6]) (ts := [(`x, .sort 0, .default)]) (b := .bvar 1)
      (by simp [ids, p, v]) (by simp [Fresh, ids, p, v]) rfl (by simp) (.deliver (.bvar rfl) .ret)) .app

theorem ΔΓ : ΔRel Δ R Γ where
  decl h hc _ := by
    unfold Δ at h
    split at h <;> cases h
    · exact ⟨_, rfl, .ctor⟩
    · exact ⟨_, rfl, .ctor⟩
    · cases hc
    · exact ⟨_, rfl, .defn rfl (by simp [v]) fun _ =>
        ⟨[(`x, .sort 0, .default), (`x, .sort 0, .default)], _, rfl, rfl, pick_tr⟩⟩
  alts h hk hd _ := by
    unfold Δ at h
    split at h <;> cases h
    simp at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hd <;> rfl
  nat h hk := by
    unfold Δ at h
    split at h <;> cases h
    simp at hk

/-- `pick (S Z) (S Z)` -/
def prog : Expr := .app (.app (c `pick) (.app (c `S) (c `Z))) (.app (c `S) (c `Z))

/-- info: "Z" -/
#guard_msgs in #eval show? (eval Δ prog)

/-- `def u0.{u} : PUnit.{u} := PUnit.unit`, and the `Nat` declarations of the frontend. -/
def Δnat : Name → Option CDecl
  | `PUnit.unit => some (.ctor 0 0)
  | `u0 => some (.defn [`u] 0 (.const `PUnit.unit [.param `u]))
  | ``Nat.zero => some (.prim 0 fun _ => some (nat 0))
  | ``Nat.succ => some (.prim 1 fun
      | [.lit (.natVal n)] => some (nat (n + 1))
      | _ => none)
  | ``Nat.casesOn => some (.cases 0 0 [(``Nat.zero, 0), (``Nat.succ, 1)])
  | `Eq.refl => some .erased
  | `Eq.casesOn => some (.cases 2 1 [(`Eq.refl, 0)])
  | _ => none

def Γnat : Name → Option LDecl
  | `PUnit.unit => some (.ctor 0 0)
  | `u0 => some (.code [] (.let (l 1 (.const `PUnit.unit [] #[])) (.return (v 1))))
  | ``Nat.zero => some (.prim 0 fun _ => some (.lit (.nat 0)))
  | ``Nat.succ => some (.prim 1 fun
      | [.lit (.nat n)] => some (.lit (.nat (n + 1)))
      | _ => none)
  | _ => none

theorem ΔΓnat : ΔRel Δnat R Γnat where
  decl h hc _ := by
    unfold Δnat at h
    split at h <;> cases h
    · exact ⟨_, rfl, .ctor⟩
    · exact ⟨_, rfl, .defn rfl .nil fun us => ⟨[], _, rfl, rfl,
        .deliver (x := v 1) (.app (h := .const `PUnit.unit []) (as := []) (by simp) (.const rfl .ctor))
          .ret⟩⟩
    · refine ⟨_, rfl, .prim fun vs ws v _ h _ => ?_⟩
      cases h; exact ⟨_, rfl, .nat⟩
    · refine ⟨_, rfl, .prim fun vs ws v hw h _ => ?_⟩
      split at h <;> cases h
      cases hw with
      | cons hv hw => cases hw; cases hv.nat_inv rfl; exact ⟨_, rfl, .nat⟩
    · cases hc
    · cases hc
    · cases hc
  alts h hk hd hv := by
    unfold Δnat at h
    split at h <;> cases h
    · simp at hk
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hd <;> simp at hv
    · simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      cases hd; simp at hv
  nat h hk := by
    unfold Δnat at h
    split at h <;> cases h
    · rfl
    · simp at hk

/-- `match n with | Z => f | S _ => g` -/
def sel : Expr := Model.mkAppN (c `N.casesOn) [◾, .bvar 0, .bvar 1, lam (.bvar 3)]

/-- `fun f' y := cases n | Z => f y | S m => g y` -/
def selCode (k : Code .pure) : Code .pure :=
  .fun (.mk (v 4) `f #[p 5] (.sort 0)
    (.cases (.mk `N (.sort 0) (v 1) #[
      .alt `Z #[] (.let (l 7 (.fvar (v 2) #[.fvar (v 5)])) (.return (v 7))),
      .alt `S #[p 6] (.let (l 7 (.fvar (v 3) #[.fvar (v 5)])) (.return (v 7)))]))) k

theorem sel_tr (hF : ∀ vs w, R (Model.instantiate sel vs) →
      Eval Δ (Model.instantiate sel vs) w → IsFun Δ w) :
    TrArg Δ R [v 1, v 2, v 3] [.fvar (v 1), .fvar (v 2), .fvar (v 3)] sel (.fvar (v 4)) k
      (selCode k) := by
  refine .casesFun (ps := #[p 5]) (by simp [v]) (by simp [Fresh, ids, p, v]) (by simp [ids])
    (fun vs w hr h => ⟨hF vs w hr h, fun _ _ _ _ _ _ => trivial⟩) ?_
  · refine .cases (np := 0) (ni := 0) (ks := [(`Z, 0), (`S, 1)]) (pre := [◾]) (major := .bvar 0)
      (minors := [.bvar 1, lam (.bvar 3)]) rfl rfl (.bvar rfl) ?_
    exact .cons rfl (by simp [Fresh, ids]) (.lam (ts := []) rfl (.deliver (.bvar rfl) .app))
      (.cons rfl (by simp [Fresh, ids, p, v])
        (.lam (ts := [(`x, .sort 0, .default)]) rfl (.deliver (.bvar rfl) .app)) .nil)

/-- `match n with | Z => ⊥ | S m => m`, where the constant `stuck` has no value. -/
def pred : Expr := Model.mkAppN (c `N.casesOn) [◾, .bvar 0, c `stuck, lam (.bvar 0)]

example : TrCode Δ R [v 1] [.fvar (v 1)] pred .ret
    (.cases (.mk `N (.sort 0) (v 1) #[.alt `Z #[] (.unreach (.sort 0)),
      .alt `S #[p 2] (.return (v 2))])) := by
  refine .cases (np := 0) (ni := 0) (ks := [(`Z, 0), (`S, 1)]) (pre := [◾]) (major := .bvar 0)
    (minors := [c `stuck, lam (.bvar 0)]) rfl rfl (.bvar rfl) ?_
  refine .cons rfl (by simp [Fresh, ids]) (.lam (ts := []) rfl (.unreach fun vs w _ h => ?_))
    (.cons rfl (by simp [Fresh, ids, p, v])
      (.lam (ts := [(`x, .sort 0, .default)]) rfl (.deliver (.bvar rfl) .ret)) .nil)
  cases h with | constErased h | constValue h | const h => cases h

end OpSem.LCNF.Examples
