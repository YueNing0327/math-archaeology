import JointEntropy.SiteDefs
import JointEntropy.RampScaledLines
import JointEntropy.SiteMoment

/-! Projection estimates for the clipped cube. Weighted axis counting
does not divide by a potentially vanishing physical cell width. -/

open Set
namespace JointEntropy.Grid.Site
open Ramp

variable {d m : ℕ} {t : ℝ}

theorem area_cont (E : Set (Cell d m)) : Continuous (totalArea E) := by
  unfold totalArea
  simp_rw [weightSum_eq]
  exact continuous_finsetSum _ fun x _ =>
    continuous_finsetProd _ fun j _ => width_continuous (x j)

theorem area_zero (E : Set (Cell (d+1) m)) : totalArea E 0 = 0 := by
  rw [totalArea, weightSum_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d+1))) (by simp [width, span])

theorem proj_zero (E : Set (Cell d m)) (k : Fin d) : proj E k 0 = 0 := by
  have h (A : Set (Fin m)) : B A 0 = 0 := by simp [B, len, cut]
  simp [proj, axes, h]

private theorem omit_nonneg (x : Cell d m) (k : Fin d) (t : ℝ) :
    0 ≤ omitMass x k t :=
  Finset.prod_nonneg fun _ _ => width_nonneg _ _

private theorem area_axes [NeZero m] (E : Set (Cell d m)) (k : Fin d) (t : ℝ) :
    totalArea E t = axes k t (fun x => len (line E k x) t) := by
  simpa only [totalArea, mul_one] using (axes_weighted E k t (fun _ => 1)).symm

theorem proj_cont (E : Set (Cell d m)) (k : Fin d) : Continuous (proj E k) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_finsetProd _ fun j _ => width_continuous (x j)).mul (B_cont (line E k x)))

theorem proj_nonneg (E : Set (Cell d m)) (k : Fin d) (ht : 0 ≤ t) :
    0 ≤ proj E k t :=
  mul_nonneg (by positivity : 0 ≤ 1/(m:ℝ))
    (Finset.sum_nonneg fun x _ => mul_nonneg (omit_nonneg x k t) (B_nonneg (line E k x) ht))

theorem proj_le [NeZero m] (E : Set (Cell d m)) (k : Fin d) (ht : 0 ≤ t) :
    proj E k t ≤ t*totalArea E t := by
  rw [area_axes E k, proj, axes, axes, mul_left_comm t]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro x _
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (B_le (line E k x) ht) (omit_nonneg x k t)

end JointEntropy.Grid.Site
