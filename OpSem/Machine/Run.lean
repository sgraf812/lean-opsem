import Init

namespace OpSem

/-- The outcome of a run. -/
inductive Run (α : Type) where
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

instance : Coe (Option α) (Run α) where
  coe | some a => ok a | none => stuck

instance : MonadLift Option Run where
  monadLift x := x

theorem lift_some : (liftM (some a) : Run α) = ok a := rfl
theorem lift_none : (liftM (none : Option α) : Run α) = stuck := rfl
theorem ok_bind {f : α → Run β} : (ok a >>= f) = f a := rfl
theorem stuck_bind {f : α → Run β} : (stuck >>= f) = stuck := rfl

end Run

end OpSem
