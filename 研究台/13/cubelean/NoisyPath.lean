/-
SPDX-License-Identifier: Apache-2.0
Shift the factors to their midpoints one axis at a time, reserving the
constant -1 for the first step. Only that step needs a separate estimate.
-/
import NoisyTransfer
import AveragePath

open Finset Function
noncomputable section
namespace CubeTest

def budget (n : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else max 1 (n / 2 - 1) + n * (1/2 - (1/2)^k)

theorem budget_first (n : ℝ) : budget n 1 - budget n 0 = max 1 (n / 2 - 1) := by
  simp [budget]

theorem budget_step (n : ℝ) {k : ℕ} (h : k ≠ 0) :
    budget n (k + 1) - budget n k = n * (1/2 * (1/2)^k) := by
  simp [budget, h, pow_succ]
  ring

namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def stage (T : Finset J) (x : Point X) : ℝ :=
  (∑ i, tensor (shift T (fun _ => 1/2) (R.H i)) x) - if T = ∅ then 1 else 0

def layer (T : Finset J) (j : J) (x : Point X) : ℝ :=
  (∑ i, 1/2 * rest (shift T (fun _ => 1/2) (R.H i)) j x) - if T = ∅ then 1 else 0

theorem stage_base : R.stage ∅ = realError R.err := by
  ext x
  rw [R.sum_formula]
  simp [stage, tensor, shift]

theorem stage_step (T : Finset J) (j : J) (h : j ∉ T) :
    (fun x => R.stage T x - R.stage (insert j T) x) = R.layer T j := by
  ext x
  simp only [stage, layer, insert_ne_empty, ite_false, sub_zero]
  rw [sub_right_comm, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => shift_step T h (fun _ => 1/2) (R.H i) x

theorem layer_omits (T : Finset J) (j : J) : Omits j (R.layer T j) := by
  intro x a
  unfold layer
  congr 1
  exact sum_congr rfl fun i _ => by rw [rest_omits _ _ x a]

omit [Fintype I] in
theorem rest_bound (T : Finset J) (j : J) (h : j ∉ T) (i : I) (x : Point X) :
    |rest (shift T (fun _ => 1/2) (R.H i)) j x| ≤ (1/2)^T.card := by
  have t : (univ.erase j).filter (· ∈ T) = T := by
    ext l
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact and_iff_right_of_imp fun hl e => h (e ▸ hl)
  rw [rest, abs_prod]
  calc
    _ ≤ ∏ l ∈ univ.erase j, (if l ∈ T then (1/2 : ℝ) else 1) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro l _
      obtain ⟨lo,hi⟩ := bit_bounds i (R.S l (x l))
      unfold shift H
      split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by rw [← prod_filter, t, prod_const]

theorem layer_bound (T : Finset J) (j : J) (h : j ∉ T) (x : Point X) :
    |R.layer T j x| ≤ budget (Fintype.card I) (T.card + 1) - budget (Fintype.card I) T.card := by
  let a := fun i => (1/2 : ℝ) * rest (shift T (fun _ => 1/2) (R.H i)) j x
  have bound : |∑ i, a i| ≤ Fintype.card I * (1/2 * (1/2 : ℝ)^T.card) := by
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    unfold a
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (R.rest_bound T j h i x) (by norm_num)
  change |(∑ i, a i) - (if T = ∅ then 1 else 0)| ≤ _
  by_cases z : T = ∅
  · have nn : 0 ≤ ∑ i, a i := by
      apply sum_nonneg
      intro i _
      refine mul_nonneg (by norm_num) (prod_nonneg fun l _ => ?_)
      simp only [shift, z, notMem_empty, ite_false, sub_zero]
      exact (bit_bounds _ _).1
    rw [ite_eq_left z, z, card_empty, budget_first]
    rw [z, card_empty, pow_zero, mul_one] at bound
    apply abs_le.mpr
    constructor
    · linarith [le_max_left (1 : ℝ) (Fintype.card I / 2 - 1)]
    · linarith [(le_abs_self _).trans bound, le_max_right (1 : ℝ) (Fintype.card I / 2 - 1)]
  · rw [ite_eq_right z, sub_zero, budget_step _ (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr z))]
    exact bound

theorem stage_end [Nonempty J] (x : Point X) :
    |R.stage univ x| ≤ Fintype.card I * (1/2 : ℝ)^Fintype.card J := by
  simp only [stage, univ_nonempty.ne_empty, ite_false, sub_zero]
  rw [← card_univ (α := I), ← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← card_univ, ← prod_const]
  apply tensor_bound
  intro j a
  simp only [shift, H, mem_univ, ite_true]
  obtain ⟨lo,hi⟩ := bit_bounds i (R.S j a)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Replacement
end CubeTest
