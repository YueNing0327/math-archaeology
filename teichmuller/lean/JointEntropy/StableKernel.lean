import JointEntropy.StableDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Positive fractional moments. The integrable majorant uses the
linear estimate at zero and the constant estimate at infinity. -/

open Set MeasureTheory
namespace Teichmuller.Mix

variable {a θ : ℝ}

theorem wave_bounds {u : ℝ} (hu : 0 ≤ u) : wave u ∈ Icc 0 (min 1 u) := by
  unfold wave
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)),
    le_min (sub_le_self _ (Real.exp_pos _).le) (by linarith only [Real.add_one_le_exp (-u)])⟩

theorem kernel_bound (ha : 0 < a) (hθ : a < θ) (C : ℝ) (hC : 0 ≤ C) :
    IntegrableOn (fun t : ℝ => min 1 (C*t^θ)*t^(-a-1)) (Ioi 0) := by
  let f (t : ℝ) := min 1 (C*t^θ)*t^(-a-1)
  have hm : Measurable f := by unfold f; fun_prop
  have hpos (t : ℝ) (ht : 0 < t) : 0 ≤ f t :=
    mul_nonneg (le_min zero_le_one (mul_nonneg hC (Real.rpow_nonneg ht.le _)))
      (Real.rpow_nonneg ht.le _)
  have hnear : IntegrableOn (fun t : ℝ => t^(θ+(-a-1))) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hθ]))
  have hfar : IntegrableOn (fun t : ℝ => t^(-a-1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith only [ha]) zero_lt_one
  change IntegrableOn f (Ioi 0)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · refine (hnear.integrable.const_mul C).mono_nonneg hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hpos t ht.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change min 1 (C*t^θ)*t^(-a-1) ≤ C*t^(θ+(-a-1))
    rw [Real.rpow_add ht.1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht.1.le _)
  · refine hfar.integrable.mono_nonneg hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        hpos t (zero_lt_one.trans ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp ht).le) _)
      (min_le_left _ _)

theorem kernel_integrable (ha : 0 < a) (hθ : a < θ) :
    IntegrableOn (kernel a θ) (Ioi 0) := by
  have hm : Measurable (kernel a θ) :=
    (measurable_const.sub (measurable_id'.pow_const θ).neg.exp).mul
      (measurable_id'.pow_const _)
  refine (kernel_bound ha hθ 1 zero_le_one).integrable.mono_nonneg
    hm.aestronglyMeasurable ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (wave_bounds (Real.rpow_nonneg (mem_Ioi.mp ht).le θ)).1
      (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (wave_bounds (Real.rpow_nonneg (mem_Ioi.mp ht).le θ)).2
      (Real.rpow_nonneg (mem_Ioi.mp ht).le _)

theorem moment_pos (ha : 0 < a) (hθ : a < θ) : 0 < moment a θ := by
  have hpos (t : ℝ) (ht : 0 < t) : 0 < kernel a θ t :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (Real.rpow_pos_of_pos ht θ)))) (Real.rpow_pos_of_pos ht _)
  have hsup : Function.support (kernel a θ) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun t ht => (hpos t ht).ne'
  unfold moment
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] kernel a θ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hpos t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (kernel_integrable ha hθ), hsup, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The substitution s = Z^(1/θ) t extracts Z^(a/θ), with the Jacobian
cancelling the extra factor from the power -(a+1). -/
theorem moment_scale (ha : 0 < a) (hθ : a < θ) {Z : ℝ} (hz : 0 ≤ Z) :
    (∫ t in Ioi (0:ℝ), wave (Z*t^θ)*t^(-a-1)) = Z^(a/θ)*moment a θ := by
  have hθ0 := ha.trans hθ
  rcases hz.eq_or_lt with h | hz
  · subst Z
    simp [wave, Real.zero_rpow (div_pos ha hθ0).ne']
  let b := Z^(1/θ)
  have hb : 0 < b := Real.rpow_pos_of_pos hz _
  have hbθ : b^θ = Z := by
    unfold b
    rw [one_div, Real.rpow_inv_rpow hz.le hθ0.ne']
  have hba : b^a = Z^(a/θ) := by
    unfold b
    rw [← Real.rpow_mul hz.le, one_div_mul_eq_div]
  calc
    _ = ∫ t in Ioi (0:ℝ), b^a * (b * kernel a θ (b*t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have ht0 := mem_Ioi.mp ht
      change wave (Z*t^θ)*t^(-a-1) = b^a * (b * kernel a θ (b*t))
      rw [kernel, Real.mul_rpow hb.le ht0.le, hbθ, Real.mul_rpow hb.le ht0.le,
        Real.rpow_sub_one hb.ne', Real.rpow_neg hb.le]
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, integral_comp_mul_left_Ioi _ _ hb,
        mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hb.ne', hba, moment]

end Teichmuller.Mix
