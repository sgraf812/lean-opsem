module

public section

namespace OpSem

/-- The outcome of a run. -/
inductive Run (α : Type u) where
  | timeout
  | stuck
  | ok (a : α)

namespace Run

protected def bind : Run α → (α → Run β) → Run β
  | timeout, _ => timeout
  | stuck, _ => stuck
  | ok a, f => f a

instance : Monad Run where
  pure := ok
  bind := Run.bind

/-- `none` is stuck. -/
def ofOption : Option α → Run α
  | some a => ok a
  | none => stuck

instance : MonadLift Option Run := ⟨ofOption⟩

@[simp] theorem ofOption_some : ofOption (some a) = ok a := by rfl
@[simp] theorem ofOption_none : ofOption (none : Option α) = stuck := by rfl
@[simp] theorem liftM_eq {x : Option α} : (liftM x : Run α) = ofOption x := by rfl
@[simp] theorem monadLift_eq {x : Option α} : (monadLift x : Run α) = ofOption x := by rfl
@[simp, grind =] theorem pure_eq : (pure a : Run α) = ok a := by rfl
@[simp, grind =] theorem ok_bind {f : α → Run β} : (ok a >>= f) = f a := by rfl
@[simp, grind =] theorem stuck_bind {f : α → Run β} : (stuck >>= f) = stuck := by rfl
@[simp, grind =] theorem timeout_bind {f : α → Run β} : (timeout >>= f) = timeout := by rfl

end Run

end OpSem
