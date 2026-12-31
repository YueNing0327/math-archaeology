/-
SPDX-License-Identifier: Apache-2.0
Approximately matching one-label occurrence vectors. The old law on one
axis and the fresh laws on every other axis determine each rollback error.
-/
import Replacement

open Finset Function
noncomputable section
namespace CubeTest

theorem Law.add {A : Type} [Fintype A] (p : Law A) (f g : A → ℝ) :
    p.E (fun a => f a + g a) = p.E f + p.E g := by
  simp only [Law.E, mul_add, sum_add_distrib]

namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def delta : ℝ := (joint R.fresh).E fun x => |realError R.err x|

def oldDelta (j : J) : ℝ :=
  (joint R.fresh).E fun x => (R.old j).E fun b => |R.rollback j x b|

def mismatch (j : J) : ℝ :=
  ∑ i, |(R.fresh j).E (R.H i j) - (R.old j).E (fun b => bit i (R.B j b))|

omit [Fintype J] [DecidableEq J] in
theorem exact_mismatch (m : R.Matched) (j : J) : R.mismatch j = 0 :=
  sum_eq_zero fun i _ => abs_eq_zero.mpr (sub_eq_zero.mpr (m i j))

theorem matched_test (j : J) (x : Point X) :
    |avg R.fresh j (realError R.err) x| ≤
      (R.old j).E (fun b => |R.rollback j x b|) + R.mismatch j := by
  have t : |avg R.fresh j (realError R.err) x - (R.old j).E (R.rollback j x)| ≤
      R.mismatch j := by
    rw [R.transfer_gap]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    simp only [rest, H, bit, prod_boole]
    split <;> norm_num
  have q := (R.old j).abs (R.rollback j x)
  rw [← sub_add_cancel (avg R.fresh j (realError R.err) x) ((R.old j).E (R.rollback j x)),
    add_comm _ (R.mismatch j)]
  exact (abs_add_le _ _).trans (add_le_add t q)

theorem axis_fee (j : J) :
    (joint R.fresh).E (fun x => |avg R.fresh j (realError R.err) x|) ≤
    R.oldDelta j + R.mismatch j := by
  refine ((joint R.fresh).mono (R.matched_test j)).trans ?_
  rw [Law.add, Law.const]
  exact le_rfl

theorem missing_bound (j : J) (L : Point X → ℝ) (o : Omits j L)
    {r : ℝ} (b : ∀ x, |L x| ≤ r) :
    corr R.fresh (realError R.err) L ≤ r * (R.oldDelta j + R.mismatch j) := by
  have r0 := (abs_nonneg _).trans (b (joint R.fresh).available.some)
  rw [← pull_avg R.fresh j _ o, mul_comm r]
  exact (le_abs_self _).trans ((corr_bound R.fresh _ _ b).trans
    (mul_le_mul_of_nonneg_right (R.axis_fee j) r0))

end Replacement
end CubeTest
