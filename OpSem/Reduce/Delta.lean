import OpSem.Syntax.CDecl
import OpSem.Syntax.Model
open Lean

namespace OpSem

inductive Delta : CDecl → Expr → Expr → Prop
  | defn : (Model.getAppArgs e).length = n →
      Delta (.defn ps n value) e (Model.mkAppN
        (Model.instantiateLevelParams ps (Model.getAppLevels e) value) (Model.getAppArgs e))
  | prim : (Model.getAppArgs e).length = n → run (Model.getAppArgs e) = some x →
      Delta (.prim n run) e x

def delta : CDecl → Expr → Option Expr
  | .defn ps n value, e =>
    if (Model.getAppArgs e).length = n then
      some (Model.mkAppN (Model.instantiateLevelParams ps (Model.getAppLevels e) value)
        (Model.getAppArgs e))
    else none
  | .prim n run, e => if (Model.getAppArgs e).length = n then run (Model.getAppArgs e) else none
  | _, _ => none

theorem Delta.of_delta (h : delta d e = some x) : Delta d e x := by
  cases d <;> simp only [delta] at h
  all_goals first
    | cases h
    | (split at h
       · first | (cases h; exact .defn ‹_›) | exact .prim ‹_› h
       · cases h)

theorem Delta.delta_eq : Delta d e x → delta d e = some x
  | .defn hn => by simp [delta, hn]
  | .prim hn h => by simp [delta, hn, h]

theorem delta_iff : delta d e = some x ↔ Delta d e x := ⟨Delta.of_delta, Delta.delta_eq⟩

theorem Delta.valueAt (h : Delta d e x) : d.valueAt (Model.getAppArgs e).length = false := by
  cases h <;> simp_all 

end OpSem
