import JointEntropy.MinAxisSwap
import JointEntropy.MinAxisLine
import JointEntropy.MinAxisCredit
import JointEntropy.MinAxisDebit

/-! Every credit is paid in the same slice. At an uncovered y the
right-hand side is zero, not the result of a limiting division by r. -/
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Quart
variable {m : ℕ} {x : ℝ}

private theorem active_int (hx : 0<x) (I : Rows m) (i : Fin m) :
    IntegrableOn (fun y => visible x i y * credit x I i y) (Ioi 0) := by
  refine ((credit_int hx I i).integrable.norm.const_mul (wid m x)).mono'
    (((visible_mono x i).measurable.aestronglyMeasurable).mul
      (credit_int hx I i).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul,abs_of_nonneg (visible_nonneg ..)]
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (visible_le hx i y) (abs_nonneg _)

theorem allocations [NeZero m] (hx : x ∈ Ioc (0:ℝ) 1)
    {I J : Rows m} {R : Fin m → Fin m → ℝ}
    (hb : ∀ j y, y∈tile x j → backing x I J j y (R j)) :
    x^2*(∑ i : Fin m, ∫ y in Ioi (0:ℝ), visible x i y * credit x I i y) ≤
    served x J + used x I R := by
  have hh : IntegrableOn (creditSum x I) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => active_int hx.1 I i
  have ho (y : ℝ) (hy : 1/x≤y) : creditSum x I y = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [clip_credit hx I i ((one_div_pos.mpr hx.1).trans_le hy) hy,mul_zero]
  rw [← integral_finsetSum _ (fun i _ => active_int hx.1 I i)]
  change x^2*(∫ y in Ioi (0:ℝ), creditSum x I y) ≤ _
  rw [split (m := m) hh hx.1 ho,← debit_sum hx.1 I J R]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
  exact setIntegral_mono_on (hh.mono_set (tile_sub hx.1 j))
    (debit_int hx.1 I J j (R j)) (tile_meas x j) fun y hy =>
      credit_bound hx.1 hy (hb j y hy)

end JointEntropy.Grid.MinAxis
