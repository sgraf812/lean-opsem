import OpSem.Reduce.Delta
import OpSem.Reduce.Iota
import OpSem.Erasure.Er
open Lean

namespace OpSem

theorem Delta.er (h : Delta d e x) (hD : ErD d d')
    (hl : Model.getAppLevels e = Model.getAppLevels e')
    (hsp : Ers (Model.getAppArgs e) (Model.getAppArgs e')) (h' : Delta d' e' x') : Er x x' := by
  cases h with
  | defn =>
    cases hD with
    | defn hv => cases h' with | defn => exact Er.mkAppN (hl ▸ hv _) hsp
  | prim _ hrun =>
    cases hD with
    | prim hr => cases h' with | prim _ hrun' => exact hr.agree hsp hrun hrun'

theorem Iota.er (h : Iota d e x) (hD : ErD d d')
    (hsp : Ers (Model.getAppArgs e) (Model.getAppArgs e')) (h' : Iota d' e' x') :
    Er x x' := by
  cases h with
  | ctor hn hm hk hj hnf hsat hmin =>
    cases hD
    cases h' with
    | ctor hn' hm' hk' hj' hnf' hsat' hmin' =>
      rcases (hsp.get hm hm').spine hk with h | ⟨h, hsp'⟩
      · simp [hk'] at h
      · rw [hk'] at h
        cases h
        rw [hj] at hj'
        cases hj'
        exact Er.mkAppN (hsp.get hmin hmin') hsp'.drop
    | erased hn' hm' hcs hmin' =>
      subst hcs
      simp only [List.map_cons, List.map_nil, List.idxOf?_singleton] at hj hnf
      split at hj
      · cases hj
        cases hnf
        exact Er.mkAppN (hsp.get hmin hmin') (Ers.replicate_of (by simp [hsat]))
      · cases hj
    | lit hn' hm' =>
      cases (hsp.get hm hm') with
      | lit => simp [Expr.getAppFn] at hk
  | erased hn hm hcs hmin =>
    cases hD
    cases h' with
    | ctor hn' hm' hk' =>
      cases Er.ofErased (hsp.get hm hm')
      simp at hk'
    | erased hn' hm' hcs' hmin' =>
      rw [hcs] at hcs'
      cases hcs'
      exact Er.mkAppN (hsp.get hmin hmin') (Ers.replicate_of (by simp))
    | lit hn' hm' => cases Er.ofErased (hsp.get hm hm')
  | lit hn hm hcs hmin =>
    cases hD
    cases h' with
    | ctor hn' hm' hk' =>
      cases (hsp.get hm hm') with
      | erased => simp at hk'
      | lit => simp [Expr.getAppFn] at hk'
    | erased hn' hm' hcs' => rw [hcs'] at hcs; simp at hcs
    | lit hn' hm' hcs' hmin' =>
      cases (hsp.get hm hm') with
      | lit =>
        have hmi := hsp.get hmin hmin'
        split
        · exact hmi
        · exact .app hmi .lit

end OpSem
