import OpSem.LCNF.Lower
import OpSem.Syntax.Subst
open Lean

namespace OpSem

namespace LCNF

theorem instantiate_bvars {us vs : List Expr} :
    (bvars us.length).map (Model.instantiate · (us.reverse ++ vs)) = us := by
  apply List.ext_getElem
  · simp [bvars]
  · intro i h₁ h₂
    simp [bvars, Model.instantiate, Model.instantiateAt, Model.liftLooseBVars_zero]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega)]
    rw [show us.length - 1 - (us.length - 1 - i) = i by omega, List.getElem?_eq_getElem h₂]

theorem instantiate_eta {us vs : List Expr} :
    Model.instantiate (Model.mkAppN (Model.liftLooseBVars 0 us.length m) (bvars us.length))
      (us.reverse ++ vs) = Model.mkAppN (Model.instantiate m vs) us := by
  rw [Model.instantiate_mkAppN, instantiate_bvars]
  congr 1
  have := Model.instantiateAt_lift (s := 0) (d := 0) (us := us.reverse) (vs := vs) (e := m)
  simpa [Model.liftLooseBVars_zero, Model.instantiate] using this

end LCNF

end OpSem
