import OpSem.Syntax.CDecl
import OpSem.Syntax.Model
open Lean

namespace OpSem

inductive Iota : CDecl → Expr → Expr → Prop
  | ctor : (Model.getAppArgs e).length = np + 1 + ni + 1 + alts.length →
      (Model.getAppArgs e)[np + 1 + ni]? = some vm → vm.getAppFn = .const k us' →
      (alts.map Prod.fst).idxOf? k = some j → (alts.map Prod.snd)[j]? = some nf →
      (Model.getAppArgs vm).length = np + nf →
      (Model.getAppArgs e)[np + 2 + ni + j]? = some minor →
      Iota (.cases np ni alts) e (Model.mkAppN minor ((Model.getAppArgs vm).drop np))
  | erased : (Model.getAppArgs e).length = np + 1 + ni + 1 + alts.length →
      (Model.getAppArgs e)[np + 1 + ni]? = some erased → alts = [(k, nf)] →
      (Model.getAppArgs e)[np + 2 + ni]? = some minor →
      Iota (.cases np ni alts) e (Model.mkAppN minor (List.replicate nf erased))
  | lit : (Model.getAppArgs e).length = np + 1 + ni + 1 + alts.length →
      (Model.getAppArgs e)[np + 1 + ni]? = some (.lit (.natVal m)) →
      alts.map Prod.fst = [``Nat.zero, ``Nat.succ] →
      (Model.getAppArgs e)[np + 2 + ni + (if m = 0 then 0 else 1)]? = some minor →
      Iota (.cases np ni alts) e (if m = 0 then minor else .app minor (.lit (.natVal (m - 1))))

def iota : CDecl → Expr → Option Expr
  | .cases np ni alts, e =>
    if (Model.getAppArgs e).length = np + 1 + ni + 1 + alts.length then do
      let vm ← (Model.getAppArgs e)[np + 1 + ni]?
      match vm with
      | .lit (.natVal m) =>
        if alts.map Prod.fst = [``Nat.zero, ``Nat.succ] then do
          let minor ← (Model.getAppArgs e)[np + 2 + ni + (if m = 0 then 0 else 1)]?
          some (if m = 0 then minor else .app minor (.lit (.natVal (m - 1))))
        else none
      | .mvar ⟨.anonymous⟩ => do
        let [(_, nf)] := alts | none
        let minor ← (Model.getAppArgs e)[np + 2 + ni]?
        some (Model.mkAppN minor (List.replicate nf erased))
      | vm => do
        let .const k _ := vm.getAppFn | none
        let j ← (alts.map Prod.fst).idxOf? k
        let nf ← (alts.map Prod.snd)[j]?
        if (Model.getAppArgs vm).length ≠ np + nf then none else
        let minor ← (Model.getAppArgs e)[np + 2 + ni + j]?
        some (Model.mkAppN minor ((Model.getAppArgs vm).drop np))
    else none
  | _, _ => none

theorem Iota.of_iota (h : iota d e = some x) : Iota d e x := by
  cases d with
  | cases np ni alts =>
    simp only [iota] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨vm, hvm, h⟩ := h
      split at h
      · split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨minor, hmin, h⟩ := h
          cases h; exact .lit ‹_› hvm ‹_› hmin
        · cases h
      · split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨minor, hmin, h⟩ := h
          cases h; exact .erased ‹_› hvm rfl hmin
        · cases h
      · split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨j, hj, nf, hnf, h⟩ := h
          split at h
          · cases h
          · simp only [Option.bind_eq_some_iff] at h
            obtain ⟨minor, hmin, h⟩ := h
            cases h
            exact .ctor ‹_› hvm ‹_› hj hnf (Decidable.of_not_not ‹_›) hmin
        · cases h
    · cases h
  | _ => cases h

theorem Iota.iota_eq : Iota d e x → iota d e = some x
  | .erased hn hm hcs hmin => by
    subst hcs
    simp [iota, hn, hm, hmin]
    rfl
  | .ctor hn hm hk hj hnf hsat hmin => by
    simp [iota, hn, hm]
    split
    · simp [Expr.getAppFn] at hk
    · simp [Expr.getAppFn] at hk
    · simp only [List.getElem?_map] at hnf
      simp [hk, hj, hnf, hsat, hmin]
  | .lit hn hm hcs hmin => by
    simp [iota, hn, hm, hcs, hmin]

theorem iota_iff : iota d e = some x ↔ Iota d e x := ⟨Iota.of_iota, Iota.iota_eq⟩

theorem Iota.valueAt (h : Iota d e x) : d.valueAt (Model.getAppArgs e).length = false := by
  cases h <;> simp_all

end OpSem
