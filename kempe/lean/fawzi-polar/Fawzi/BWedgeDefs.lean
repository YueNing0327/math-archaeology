import Mathlib.Algebra.Ring.Basic

/-! Ordered sums of products of distinct entries of a sequence. -/

namespace Fawzi.B
variable {A : Type*} [Ring A]

/-- The order k wedge of the first n terms, taken in increasing order. -/
def wedgeSum (v : ℕ → A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => wedgeSum v n (k+1) + wedgeSum v n k * v n

@[simp] theorem wedgeSum_zero (v : ℕ → A) (n : ℕ) : wedgeSum v n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem wedgeSum_zero_succ (v : ℕ → A) (k : ℕ) : wedgeSum v 0 (k+1) = 0 := rfl

theorem wedgeSum_succ_succ (v : ℕ → A) (n k : ℕ) :
    wedgeSum v (n+1) (k+1) = wedgeSum v n (k+1) + wedgeSum v n k * v n := rfl

theorem wedgeSum_eq_zero_of_lt (v : ℕ → A) {n k : ℕ} (h : n < k) : wedgeSum v n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => exact (Nat.lt_irrefl 0 h).elim
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ k =>
      rw [wedgeSum_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h),
        zero_mul, zero_add]

end Fawzi.B

