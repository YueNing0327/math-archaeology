/-
SPDX-License-Identifier: Apache-2.0
A path-independent averaging principle. No ordering of axes is required:
average the estimates indexed by all possible last axes in one induction.
-/
import AxisLaw

open Finset Function
noncomputable section
namespace CubeTest

variable {J : Type} [DecidableEq J]

/-- If adding j in position s costs at most (B(s)-B(s-1)) times e(j),
the total cost is at most B times the mean of the e's. No positivity or
monotonicity assumptions on the functions are needed. -/
theorem average_path (D : Finset J → ℝ) (e : J → ℝ) (B : ℕ → ℝ)
    (base : D ∅ = 0) (zero : B 0 = 0)
    (step : ∀ S j, j ∉ S →
      D (insert j S) ≤ D S + (B (S.card + 1) - B S.card) * e j)
    (S : Finset J) :
    (S.card : ℝ) * D S ≤ B S.card * ∑ j ∈ S, e j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S = ∅
    · simp [h, zero]
    have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    by_cases hs : S.card = 1
    · obtain ⟨j, rfl⟩ := card_eq_one.mp hs
      simpa [zero, base] using step ∅ j (notMem_empty j)
    let d := S.card - 1
    have hd : d + 1 = S.card := Nat.sub_add_cancel hp
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    let b := B d
    let a := B S.card
    let u := ∑ j ∈ S, e j
    have each (j : J) (hj : j ∈ S) : (d : ℝ) * D S ≤
        b * (u - e j) + d * (a - b) * e j := by
      have t := step (S.erase j) j (notMem_erase _ _)
      have q := ih (S.erase j) (erase_ssubset hj)
      have de : (S.erase j).card = d := card_erase_of_mem hj
      rw [insert_erase hj, de, hd] at t
      rw [de, sum_erase_eq_sub hj] at q
      calc
        _ ≤ d * (D (S.erase j) + (B S.card - B d) * e j) :=
          mul_le_mul_of_nonneg_left t hd0.le
        _ = d * D (S.erase j) + d * (a - b) * e j := by dsimp [a,b]; ring
        _ ≤ _ := add_le_add_left q _
    have t := sum_le_sum each
    simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib] at t
    have hd' : (S.card : ℝ) = d + 1 := by exact_mod_cast hd.symm
    apply le_of_mul_le_mul_left _ hd0
    change (S.card : ℝ) * (d * D S) ≤ b * (S.card * u - u) + d * (a - b) * u at t
    change (d : ℝ) * (S.card * D S) ≤ d * (a * u)
    rw [hd'] at t ⊢
    linarith only [t]

end CubeTest
