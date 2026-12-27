import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Strict interlacing patterns, written with zero-based entries. -/
namespace Fawzi.B

def gtCount : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 1
  | r+1, y => ∑ z ∈ Fintype.piFinset (fun i : Fin r => Finset.Ico (y i.castSucc) (y i.succ)),
      gtCount z

end Fawzi.B
