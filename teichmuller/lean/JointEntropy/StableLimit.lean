import JointEntropy.StableDefs
import JointEntropy.StableKernel
import JointEntropy.StablePareto
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A finite Pareto block has an exact scaled tail for positive block
size. As the block grows, the cutoff vanishes from the right. -/
open Set MeasureTheory Filter
open scoped Topology
namespace Teichmuller.Mix

variable {θ z : ℝ}

private theorem scaled_rate_nonneg (θ : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    0 ≤ rate θ N * z := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hz

private theorem scaled_rate_power (hθ : 0 < θ) (hz : 0 ≤ z) {N : ℕ} (hN : 0 < N) :
    (N:ℝ) * (rate θ N * z)^θ = z^θ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [rate, Real.mul_rpow (Real.rpow_nonneg hN'.le _) hz, ← Real.rpow_mul hN'.le,
    neg_mul, div_mul_cancel₀ _ hθ.ne', Real.rpow_neg_one, ← mul_assoc,
    mul_inv_cancel₀ hN'.ne', one_mul]

private theorem scaled_rate_zero (hθ : 0 < θ) (hz : 0 ≤ z) :
    Tendsto (fun N : ℕ => rate θ N * z) atTop (𝓝[≥] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun N => scaled_rate_nonneg θ hz N⟩
  have hr : Tendsto (rate θ) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop
  simpa only [zero_mul] using hr.mul_const z

private theorem tail_limit (hθ : 0 < θ) (hz : 0 ≤ z)
    (hi : IntegrableOn (kernel θ 1) (Ioi 0)) :
    Tendsto (fun N : ℕ => tail θ (rate θ N * z)) atTop (𝓝 (tail θ 0)) :=
  hi.continuousWithinAt_Ici_primitive_Ioi.tendsto.comp (scaled_rate_zero hθ hz)

private theorem tail_bound (hz : 0 ≤ z) (hi : IntegrableOn (kernel θ 1) (Ioi 0)) :
    tail θ z ≤ tail θ 0 := by
  refine setIntegral_mono_set hi ?_ (.of_forall fun _ h => Ioi_subset_Ioi hz h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_))
    (Real.rpow_nonneg hx'.le _)
  exact neg_nonpos.mpr (Real.rpow_nonneg hx'.le _)

theorem factor_pos (hθ : 0 < θ) (ht : θ < 1) : 0 < factor θ :=
  mul_pos hθ (moment_pos hθ ht)

private theorem scaled_gap_eq (hθ : 0 < θ) (ht : θ < 1) (hz : 0 ≤ z)
    {N : ℕ} (hN : 0 < N) :
    (N:ℝ) * gap θ (rate θ N * z) = θ * tail θ (rate θ N * z) * z^θ := by
  rw [gap_eq hθ ht (scaled_rate_nonneg θ hz N), ← mul_assoc,
    mul_left_comm (N:ℝ) θ, scaled_rate_power hθ hz hN, mul_right_comm]

theorem gap_bound (hθ : 0 < θ) (ht : θ < 1) (hz : 0 ≤ z) (N : ℕ) :
    (N:ℝ) * gap θ (rate θ N * z) ≤ factor θ * z^θ := by
  have hv := Real.rpow_nonneg hz θ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (factor_pos hθ ht).le hv
  rw [scaled_gap_eq hθ ht hz hN]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tail_bound (scaled_rate_nonneg θ hz N) (kernel_integrable hθ ht)) hθ.le) hv

theorem gap_lim (hθ : 0 < θ) (ht : θ < 1) (hz : 0 ≤ z) :
    Tendsto (fun N : ℕ => (1-gap θ (rate θ N*z))^N) atTop
      (𝓝 (Real.exp (-(factor θ*z^θ)))) := by
  have htail := tail_limit hθ hz (kernel_integrable hθ ht)
  have hgap : Tendsto (fun N : ℕ => (N:ℝ) * -gap θ (rate θ N*z)) atTop
      (𝓝 (-(factor θ*z^θ))) := by
    refine (((htail.const_mul θ).mul_const (z^θ)).neg).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [mul_neg, scaled_gap_eq hθ ht hz hN]
  simpa only [sub_eq_add_neg] using
    (Real.tendsto_one_add_pow_exp_of_tendsto (g := fun N => -gap θ (rate θ N*z)) hgap)

end Teichmuller.Mix
