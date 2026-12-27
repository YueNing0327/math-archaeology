import JointEntropy.LinearDefs
import JointEntropy.Weights

/-! Linear weights for smooth compactly supported competitors. Each
coordinate moment is integrable because the derivative has compact support. -/
open MeasureTheory
namespace Teichmuller

variable {n : ℕ} {u : Point n → ℝ} {a : Table n}

private theorem linear_row_nonneg (ha : 0 ≤ a) (i : Fin n) :
    0 ≤ ∫ x, weight a 1 i x * |fderiv ℝ u x (Pi.single i 1)| :=
  integral_nonneg fun x => mul_nonneg (weight_nonneg ha 1 i x) (abs_nonneg _)

theorem linear_weight_nonneg (ha : 0 ≤ a) :
    0 ≤ ∑ i, ∫ x, weight a 1 i x * |fderiv ℝ u x (Pi.single i 1)| :=
  Finset.sum_nonneg fun i _ => linear_row_nonneg ha i

theorem linear_moment_integrable (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (i j : Fin n) :
    Integrable (fun x : Point n => |x j| * |fderiv ℝ u x (Pi.single i 1)|) volume := by
  have hD : Continuous (fun x => fderiv ℝ u x (Pi.single i 1)) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => fderiv ℝ u x (Pi.single i 1)) :=
    (hc.fderiv ℝ).comp_left (g := fun f : Point n →L[ℝ] ℝ => f (Pi.single i 1)) rfl
  exact ((continuous_apply j).abs.mul hD.abs).integrable_of_hasCompactSupport
    (hs.abs.mul_left (f := fun x : Point n => |x j|))

theorem linear_weight (ha : 0 ≤ a) (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∑ i, ∑ j, ENNReal.ofReal (a i j) *
        (∫⁻ x, ENNReal.ofReal (|x j| * |fderiv ℝ u x (Pi.single i 1)|))) =
      ENNReal.ofReal (∑ i, ∫ x, weight a 1 i x * |fderiv ℝ u x (Pi.single i 1)|) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => linear_row_nonneg ha i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let m (j : Fin n) (x : Point n) := |x j| * |fderiv ℝ u x (Pi.single i 1)|
  have hm (j : Fin n) : Integrable (m j) volume := linear_moment_integrable hd hc i j
  have hm0 (j : Fin n) (x : Point n) : 0 ≤ m j x := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have he (x : Point n) : weight a 1 i x * |fderiv ℝ u x (Pi.single i 1)| =
      ∑ j, a i j * m j x := by
    simp only [weight, div_one, Real.rpow_one, Finset.sum_mul, mul_assoc, m]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (hm j).const_mul (a i j)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      integral_nonneg (fun x => mul_nonneg (ha i j) (hm0 j x)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ENNReal.ofReal_mul (ha i j),
    ofReal_integral_eq_lintegral_ofReal (hm j) (.of_forall (hm0 j))]

end Teichmuller
