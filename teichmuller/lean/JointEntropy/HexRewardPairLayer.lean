import JointEntropy.HexRewardPairBase
import JointEntropy.Split

/-! A level law with envelope K differs from the original row law by
a signed measure of mass zero. All powers and constants have already
been absorbed in K; no global factor multiplies the reward. -/

open MeasureTheory Set
open scoped ENNReal
namespace JointEntropy.Hex

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν ξ : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ a m : ℝ} {K : ℝ → ℝ}

theorem reward_law_dominated (hK : Domination K a m)
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ ν.real S + K (ν.real S)) :
    ξ ≤ (8 : ℝ≥0∞) • ν := by
  refine Measure.le_iff.mpr fun S hS => ?_
  have h : ξ.real S ≤ 8 * ν.real S := by
    linarith only [hξ S hS, hK.left _ ⟨measureReal_nonneg, measureReal_le_one (μ := ν) (s := S)⟩]
  rw [smul_apply, smul_eq_mul,
    ← ENNReal.toReal_le_toReal (measure_ne_top ξ S)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν S)), ENNReal.toReal_mul]
  simpa only [ENNReal.toReal_ofNat, measureReal_def] using h

theorem reward_integrable_height (hm : Measurable v) (hfin : (range v).Finite) :
    Integrable v ν := by
  obtain ⟨C,hC⟩ := hfin.isCompact.exists_bound_of_continuousOn
    (continuous_id' (X := ℝ)).continuousOn
  exact Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun y => hC _ (mem_range_self y))

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] in
theorem reward_layers (hm : Measurable v) (hv : Integrable v ν)
    (hw : Integrable v ξ) (hv0 : ∀ y, 0 ≤ v y)
    (hlevel : ∀ t : ℝ, level ξ v t = level ν v t + K (level ν v t)) :
    (∫ t in Ioi (0:ℝ), K (level ν v t)) = (∫ y, v y ∂ξ) - ∫ y, v y ∂ν := by
  rw [hw.integral_eq_integral_meas_lt (.of_forall hv0),
    hv.integral_eq_integral_meas_lt (.of_forall hv0)]
  change _ = (∫ t in Ioi (0:ℝ), level ξ v t) - (∫ t in Ioi (0:ℝ), level ν v t)
  rw [← integral_sub (level_integrable hm hw hv0) (level_integrable hm hv hv0)]
  exact integral_congr_ae (.of_forall fun t => by simp only [hlevel, add_sub_cancel_left])

theorem reward_difference {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hv : Integrable v ν) (hvξ : Integrable v ξ)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (hsplit : α + ν = β + ξ) (hβν : β ≤ ν)
    (hc : α.real univ = β.real univ → ∀ S : Set Y, MeasurableSet S →
      let A := α.real S
      let B := β.real S
      let M := α.real univ
      (1/2 : ℝ)*A*(1-B/M) + ρ*B*(1-A/M) ≤ reward a m (ν.real S)) :
    (∫ y, v y ∂ξ) - (∫ y, v y ∂ν) ≤ (∫ x, reward a m (occ ν f x) ∂μ) := by
  have heq : α.real univ = β.real univ := by
    have h := congrArg (fun δ : Measure Y => δ.real univ) hsplit
    simpa only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      probReal_univ, add_left_inj] using h
  have hvβ := hv.mono_measure hβν
  have hvα : Integrable v α := by
    have hs := hvβ.add_measure hvξ
    rw [← hsplit] at hs
    exact hs.mono_measure (fun S => self_le_add_right (α S) (ν S))
  have hd : (∫ y, v y ∂ξ) - (∫ y, v y ∂ν) = (∫ y, v y ∂α) - ∫ y, v y ∂β := by
    have h := congrArg (fun δ : Measure Y => ∫ y, v y ∂δ) hsplit
    rw [integral_add_measure hvα hv, integral_add_measure hvβ hvξ] at h
    linarith only [h]
  rw [hd]
  exact pair_reward_bound hf hf01 hvα hvβ hgeo heq (hc heq)

end JointEntropy.Hex
