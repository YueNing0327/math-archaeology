import Fawzi.BWedgeDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Algebra.Basic

open Finset

namespace Fawzi.B

variable {A : Type*} [Ring A] (v : ℕ → A)

/-- Concatenating the sequence convolves the ordered products, with no
commutativity assumption on the target ring. -/
theorem wedgeSum_add (a b k : ℕ) :
    wedgeSum v (a+b) k =
      ∑ j ∈ range (k+1), wedgeSum v a j * wedgeSum (fun i => v (a+i)) b (k-j) := by
  induction b generalizing k with
  | zero =>
    rw [Nat.add_zero, sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))]
    · simp
    intro j hj hjk
    have h : 0 < k-j := by rw [mem_range] at hj; omega
    rw [wedgeSum_eq_zero_of_lt _ h, mul_zero]
  | succ b ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [← Nat.add_assoc, wedgeSum_succ_succ, ih (k+1), ih k, sum_mul,
        sum_range_succ (n := k+1), sum_range_succ (n := k+1), add_right_comm,
        ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl ?_
        intro j hj
        rw [mem_range] at hj
        rw [show k+1-j = k-j+1 by omega, wedgeSum_succ_succ, mul_add, mul_assoc]
      · simp

variable (h : ∀ i j, v i * v j = -(v j * v i)) (h0 : ∀ i, v i * v i = 0)

include h in
theorem wedgeSum_one_anticommute (n j : ℕ) :
    v j * wedgeSum v n 1 = -(wedgeSum v n 1 * v j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wedgeSum_succ_succ, wedgeSum_zero, one_mul, mul_add, ih, h j n, add_mul, neg_add]

include h in
theorem wedgeSum_two_commute (n j : ℕ) :
    v j * wedgeSum v n 2 = wedgeSum v n 2 * v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wedgeSum_succ_succ, mul_add, add_mul, ih, ← mul_assoc, wedgeSum_one_anticommute v h,
      neg_mul, mul_assoc, h j n, mul_neg, neg_neg, mul_assoc]

include h h0 in
theorem wedgeSum_mul_one (n k : ℕ) :
    wedgeSum v n k * wedgeSum v n 1 = if k % 2 = 0 then wedgeSum v n (k+1) else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [wedgeSum_succ_succ v n k, wedgeSum_succ_succ v n 0, wedgeSum_zero, one_mul,
        mul_add, add_mul, add_mul, mul_assoc, wedgeSum_one_anticommute v h, mul_neg,
        ← mul_assoc, mul_assoc (wedgeSum v n k) (v n) (v n), h0, mul_zero, add_zero,
        ih (k+1), ih k, wedgeSum_succ_succ v n (k+1)]
      split_ifs <;> first | omega | simp

include h h0 in
theorem wedgeSum_odd (n t : ℕ) :
    wedgeSum v n (2*t+1) = wedgeSum v n (2*t) * wedgeSum v n 1 := by
  rw [wedgeSum_mul_one v h h0, ite_eq_left (by omega)]

include h h0 in
theorem wedgeSum_mul_two (n k : ℕ) :
    wedgeSum v n k * wedgeSum v n 2 = (k/2+1) • wedgeSum v n (k+2) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [wedgeSum_succ_succ v n k, wedgeSum_succ_succ v n 1, mul_add, add_mul, add_mul,
        mul_assoc, wedgeSum_two_commute v h, ← mul_assoc, ih (k+1), ih k,
        ← mul_assoc (wedgeSum v n (k+1)) (wedgeSum v n 1),
        wedgeSum_mul_one v h h0, ← mul_assoc (wedgeSum v n k * v n),
        mul_assoc (wedgeSum v n k) (v n), wedgeSum_one_anticommute v h, mul_neg, neg_mul,
        mul_assoc (wedgeSum v n k), mul_assoc (wedgeSum v n 1), h0, mul_zero, mul_zero,
        neg_zero, add_zero, wedgeSum_succ_succ v n (k+2), smul_add]
      split_ifs with hk
      · rw [show (k+1)/2+1 = (k/2+1)+1 by omega, smul_mul_assoc, add_assoc,
          add_smul (k/2+1) 1 (wedgeSum v n (k+2) * _), one_smul]
      · rw [show (k+1)/2+1 = k/2+1 by omega, smul_mul_assoc, zero_mul, add_zero]

include h h0 in
theorem wedgeSum_even (n t : ℕ) :
    t.factorial • wedgeSum v n (2*t) = wedgeSum v n 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← ih, smul_mul_assoc, wedgeSum_mul_two v h h0,
      show 2*t/2+1 = t+1 by omega, smul_smul, Nat.factorial_succ, Nat.mul_comm t.factorial,
      Nat.mul_succ]

end Fawzi.B

