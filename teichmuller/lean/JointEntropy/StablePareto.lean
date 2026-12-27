import JointEntropy.StableParetoBase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Laplace gap under the normalized Pareto law. The dilation identity
is exact, including at zero; it requires no finite first moment. -/
open Set MeasureTheory
namespace Teichmuller.Mix
variable {θ z : ℝ}

theorem gap_mem (hθ : 0 < θ) (hz : 0 ≤ z) : gap θ z ∈ Icc (0:ℝ) 1 := by
  let := pareto_prob hθ
  have hn : 0 ≤ᵐ[pareto θ] (fun x => wave (z * max x 1)) := by
    filter_upwards with x
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hz (zero_le_one.trans (le_max_right _ _)))))
  have hu := integral_mono_of_nonneg hn (integrable_const (μ := pareto θ) (1:ℝ))
    (Filter.Eventually.of_forall fun _ => sub_le_self _ (Real.exp_pos _).le)
  exact ⟨integral_nonneg_of_ae hn, by simpa [gap] using hu⟩

theorem gap_eq (hθ : 0 < θ) (_ht : θ < 1) (hz : 0 ≤ z) :
    gap θ z = θ*z^θ * tail θ z := by
  rcases hz.eq_or_lt with he | hz
  · subst z
    simp [gap, wave, Real.zero_rpow hθ.ne']
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (θ*x^(-θ-1))) :=
    (measurable_const.mul (measurable_id'.pow_const _)).ennreal_ofReal
  have hs := integral_comp_mul_left_Ioi' (kernel θ 1) 1 hz
  rw [mul_one, smul_eq_mul] at hs
  rw [gap, pareto, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), tail,
    ← hs, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' := (mem_Ioi.mp hx).le
  have hx0 := zero_le_one.trans hx'
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hθ.le (Real.rpow_nonneg hx0 _)),
    max_eq_left hx', kernel, Real.rpow_one, Real.mul_rpow hz.le hx0,
    Real.rpow_sub_one hz.ne', Real.rpow_neg hz.le]
  have hp := Real.rpow_pos_of_pos hz θ
  field_simp

end Teichmuller.Mix
