import OpSem.Erasure.Demands
import OpSem.Examples.Programs
open Lean OpSem.Examples

namespace OpSem

variable {Δ : Name → Option CDecl}

/-! The erasure of the data `3` in `Nat.add 3 1` is an instance of `Er`, and the result demands `◾`. -/

example : Er (mkAppN (c `Nat.add) #[nat 3, nat 1]) (mkAppN (c `Nat.add) #[◾, nat 1]) :=
  .app (.app .const .erased) .lit

example (h : Δ `Nat.add = some (.prim 2 run)) (hrun : run [◾, nat 1] = none) : Demands Δ (mkAppN (c `Nat.add) #[◾, nat 1]) :=
  .app (.app (.constValue h rfl) (.value rfl h (.strict .erased) rfl))
    (.const rfl h (.strict .lit) (.prim rfl hrun (by simp [Model.getAppArgs])))

example (h : Δ `C = some (.cases 0 0 [(`F, 0), (`T, 0)])) :
    ¬ Demands Δ (.app (.app (c `C) (.sort 0)) ◾) :=
  fun hd => hd.not_eval (.app (.app (.constValue h rfl) (.value rfl h .lazy rfl))
    (.value rfl h (.strict .erased) rfl))

example (h : Δ `p = some (.prim 1 fun _ => some (nat 5))) : ¬ Demands Δ (.app (c `p) ◾) :=
  fun hd => hd.not_eval (.app (.constValue h rfl)
    (.const rfl h (.strict .erased) (.delta (.prim rfl rfl) .lit)))

end OpSem
