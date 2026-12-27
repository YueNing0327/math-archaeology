import JointEntropy.FirstDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The tent kernels in alternate §2.2 generate geometric column entropy.
Although the weight dt/t is infinite, the weighted integrand is bounded by 1. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

private lemma tent_div_bound {t u : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    ‖tent t u / t‖ ≤ 1 := by
  have h : 0 ≤ tent t u := sub_nonneg.mpr (le_min
    (mul_le_of_le_one_right ht.1.le hu.2) (mul_le_of_le_one_left hu.1 ht.2))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h ht.1.le), div_le_iff₀ ht.1, one_mul]
  exact (sub_le_self _ (mul_nonneg ht.1.le hu.1)).trans (min_le_left _ _)

/-- The entropy decomposition holds at u=0 and u=1 as well. -/
theorem H_eq_tent_integral {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    H u = ∫ t in Ioo (0:ℝ) 1, tent t u / t := by
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0, H_zero]
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp only [tent, min_eq_right (mem_Ioo.mp ht).1.le, mul_zero, sub_zero, zero_div]
  have hi : IntegrableOn (fun t => tent t u / t) (Ioc (0:ℝ) 1) := by
    unfold IntegrableOn
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold tent; fun_prop) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using tent_div_bound ht hu
  have hi₁ := hi.mono_set (Ioc_subset_Ioc_right hu.2)
  have hi₂ := hi.mono_set (Ioc_subset_Ioc_left hu.1)
  have hl : (∫ t in Ioc (0:ℝ) u, tent t u / t) = u * (1-u) := by
    calc
      _ = ∫ _ in Ioc (0:ℝ) u, 1-u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        have ht0 : 0 < t := ht.1
        dsimp only
        rw [tent, min_eq_left ht.2]
        field_simp
      _ = _ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero,
        max_eq_left hu.1]
  have hr : (∫ t in Ioc u 1, tent t u / t) =
      u * Real.log (1/u) - (1-u)*u := by
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc u 1) :=
      continuousOn_id.inv₀ (fun _ ht => (lt_of_lt_of_le h0 ht.1).ne')
    have hii : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc u 1) :=
      hinv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      _ = ∫ t in Ioc u 1, u*t⁻¹ - u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        have ht0 : 0 < t := lt_trans h0 ht.1
        dsimp only
        rw [tent, min_eq_right ht.1.le]
        field_simp
      _ = _ := by
        rw [integral_sub (hii.const_mul u) (integrable_const u), integral_const_mul,
          ← intervalIntegral.integral_of_le hu.2, integral_inv_of_pos h0 zero_lt_one,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hu.2)]
  rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hu.1 hu.2,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi₁ hi₂, hl, hr,
      one_div, Real.log_inv]
  unfold H Real.negMulLog
  ring

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
    {u : X → ℝ} {w : Z → ℝ} {K : ℝ}

private theorem tent_prod (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0:ℝ) 1) :
    Integrable (uncurry (fun x t => tent t (u x) / t))
      (μ.prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold tent uncurry; fun_prop) 1 ?_
  have ha : ∀ᵐ p ∂μ.prod (volume.restrict (Ioo (0:ℝ) 1)), p.2 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ha] with p hp using tent_div_bound (Ioo_subset_Ioc_self hp) (hu01 p.1)

/-- Fubini for the weighted tent integral, with no singularity at the endpoints. -/
theorem entropy_eq_tent_integral (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0:ℝ) 1) :
    entropy μ u = ∫ t in Ioo (0:ℝ) 1, ∫ x, tent t (u x) / t ∂μ := by
  unfold entropy
  simp_rw [fun x => H_eq_tent_integral (hu01 x)]
  exact integral_integral_swap (tent_prod hu hu01)

/-- The two-direction analogue, for the second line of alternate (8). -/
theorem entropy_of_tents_both {L : ℝ}
    (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (hw : Measurable w) (hw01 : ∀ z, w z ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, (∫ x, tent t (u x) ∂μ) ≤
      K * (∫ z, tent t (w z) ∂ν) + L * (∫ z, tent t (1-w z) ∂ν)) :
    entropy μ u ≤ K * entropy ν w + L * entropy ν (fun z => 1-w z) := by
  have hc : Measurable (fun z => 1-w z) := measurable_const.sub hw
  have hc01 (z : Z) : 1-w z ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hw01 z).2, sub_le_self _ (hw01 z).1⟩
  have hi := (tent_prod (μ := ν) hw hw01).integral_prod_right.const_mul K
  have hj := (tent_prod (μ := ν) hc hc01).integral_prod_right.const_mul L
  simp only [uncurry] at hi hj
  rw [entropy_eq_tent_integral hu hu01, entropy_eq_tent_integral hw hw01,
    entropy_eq_tent_integral hc hc01, ← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_ae (tent_prod hu hu01).integral_prod_right (hi.add hj)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change (∫ x, tent t (u x) / t ∂μ) ≤
    K * (∫ z, tent t (w z) / t ∂ν) + L * (∫ z, tent t (1-w z) / t ∂ν)
  rw [integral_div, integral_div, integral_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (h t ht) (mem_Ioo.mp ht).1.le

/-- A common constant for all tents passes unchanged to entropy. -/
theorem entropy_of_tents
    (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (hw : Measurable w) (hw01 : ∀ z, w z ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, (∫ x, tent t (u x) ∂μ) ≤ K * (∫ z, tent t (w z) ∂ν)) :
    entropy μ u ≤ K * entropy ν w := by
  simpa only [zero_mul, add_zero] using entropy_of_tents_both (μ := μ) (ν := ν)
    (K := K) (L := 0) hu hu01 hw hw01 (fun t ht => by simpa using h t ht)

end JointEntropy

