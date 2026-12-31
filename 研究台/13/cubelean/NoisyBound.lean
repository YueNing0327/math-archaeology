/-
SPDX-License-Identifier: Apache-2.0
Noisy single-axis rollback theorem, including mismatch of label appearances.
-/
import NoisyPath

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def spent (T : Finset J) : ℝ := corr R.fresh (realError R.err) (R.stage ∅) -
  corr R.fresh (realError R.err) (R.stage T)

theorem path_bound (T : Finset J) :
    (T.card : ℝ) * R.spent T ≤
    budget (Fintype.card I) T.card * ∑ j ∈ T, (R.oldDelta j + R.mismatch j) := by
  apply average_path R.spent (fun j => R.oldDelta j + R.mismatch j)
    (budget (Fintype.card I)) (by simp [spent]) (by simp [budget])
  intro U j h
  apply sub_le_iff_le_add'.mp
  rw [spent, spent, sub_sub_sub_cancel_left, ← corr_sub, R.stage_step U j h]
  exact R.missing_bound j _ (R.layer_omits U j) (R.layer_bound U j h)

theorem energy [Nonempty J] :
    (1 - Fintype.card I / (2 : ℝ) ^ Fintype.card J) * R.delta ≤ R.spent univ := by
  let f := realError R.err
  have h₁ : R.delta ≤ corr R.fresh f (R.stage ∅) := by
    rw [R.stage_base]
    apply Law.mono
    intro x
    simpa only [sq, f, realError] using integer_square (R.err x)
  have h₂ : corr R.fresh f (R.stage univ) ≤
      R.delta * (Fintype.card I * (1/2 : ℝ)^Fintype.card J) :=
    (le_abs_self _).trans (corr_bound R.fresh f _ R.stage_end)
  unfold spent
  refine le_trans ?_ (sub_le_sub h₁ h₂)
  rw [div_pow, one_pow]
  apply le_of_eq
  ring

/-- Formula (8) with the arithmetic mean, the full first-step saving and
arbitrary occurrence discrepancies. No exactness assumption of any kind.
The inequality is informative when n < 2^k. -/
theorem noisy [Nonempty J] :
    (1 - Fintype.card I / (2 : ℝ)^Fintype.card J) * R.delta ≤
      (max 1 (Fintype.card I / (2 : ℝ) - 1) +
       Fintype.card I * (1/2 - (1/2 : ℝ)^Fintype.card J)) *
        ((∑ j, (R.oldDelta j + R.mismatch j)) / Fintype.card J) := by
  refine R.energy.trans ?_
  have hp : 0 < Fintype.card J := Fintype.card_pos
  have t := R.path_bound univ
  rw [card_univ, budget, ite_eq_right hp.ne'] at t
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (R.spent univ)]
  exact t

end Replacement
end CubeTest
