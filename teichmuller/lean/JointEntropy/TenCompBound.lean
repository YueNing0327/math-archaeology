import JointEntropy.TenCompPhi
import JointEntropy.TenCompCurve
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
Uniform domination on every measurable subset of a unit-mass set.
The tag may diverge as the mass tends to zero; the profile's slope,
however, has the factor of mass needed to bound the logarithm.
-/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten.Comp

@[simp] theorem total_empty (r : ℝ) (w : ℝ → ℝ) : total r w ∅ = 0 := by
  simp [total, bill, refund, curve]

private theorem ratio_mem (A : Set ℝ) : delta A / volume.real A ∈ Icc (0:ℝ) (Real.log 2) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : 0 < 2 * Real.log 2 := by positivity
  obtain ⟨hl, hu⟩ := height_at_bounds (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173) A
  have hn : 0 ≤ volume.real A := measureReal_nonneg
  refine ⟨div_nonneg (mul_nonneg hc'.le hl) hn, ?_⟩
  rcases hn.eq_or_lt with h | h
  · simpa [← h] using hc.le
  rw [div_le_iff₀ h, delta, JointEntropy.Comp.delta, feeAt, mul_comm (2 * Real.log 2)]
  exact (le_div_iff₀ hc').mp hu

private theorem profile_domination {l d : ℝ} {f : ℝ → ℝ} (hf : Profile l f)
    (hl : l ≤ 1) (hd : d/l ∈ Icc (0:ℝ) (Real.log 2)) :
    |f (tag l d)| ≤ |f 0| + 1.431*(1 + Real.log 2) := by
  have ht : tag l d ≤ 0 := sub_nonpos.mpr ((Real.log_nonpos hf.nonneg hl).trans hd.1)
  have hn : 0 ≤ f 0 - f (tag l d) :=
    (mul_nonneg hf.nonneg (sub_nonneg.mpr ht)).trans (hf.lower ht)
  have hm : l*(0-tag l d) ≤ 1 + Real.log 2 := by
    have hc : l*(d/l) ≤ Real.log 2 :=
      (mul_le_of_le_one_left hd.1 hl).trans hd.2
    have h := Real.negMulLog_le_one_sub_self hf.nonneg
    unfold tag JointEntropy.Comp.tag
    unfold Real.negMulLog at h
    linarith only [h, hc, hf.nonneg]
  have hu := hf.upper ht
  apply abs_le.mpr
  constructor
  · linarith only [hu, hm, neg_le_abs (f 0)]
  · linarith only [hn, le_abs_self (f 0), hd.1, hd.2]

/-- An integrable weight w is sufficient; neither bounded w nor a uniform
positive lower bound on the nonempty section lengths is required. -/
theorem total_bound {U : Set ℝ} {r : ℝ} {w : ℝ → ℝ}
    (hr : admissible r) (hU : MeasurableSet U) (hu : volume U = 1) (hw : IntegrableOn w U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Set ℝ, MeasurableSet A → A ⊆ U → |total r w A| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    phi_continuous.continuousOn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr hlog.le))
  have hfin : volume U ≠ ⊤ := by rw [hu]; simp
  let g (y : ℝ) := |price r (0+w y)|
  have hgi : IntegrableOn g U := (curve_integrable hr hU hfin hw 0).integrable.abs
  have hg0 (y : ℝ) : 0 ≤ g y := abs_nonneg _
  have hmass : 0 ≤ ∫ y in U, g y := integral_nonneg hg0
  refine ⟨(∫ y in U, g y) + 1.431*(1 + Real.log 2) + M, by positivity, ?_⟩
  intro A hA hsub
  have hlo : 0 ≤ volume.real A := measureReal_nonneg
  have hhi : volume.real A ≤ 1 :=
    (measureReal_mono hsub hfin).trans_eq (by rw [measureReal_def, hu, ENNReal.toReal_one])
  have hzero : |curve r w A 0| ≤ ∫ y in U, g y :=
    abs_integral_le_integral_abs.trans (setIntegral_mono_set hgi (.of_forall hg0)
      (.of_forall fun _ h => hsub h))
  have hf := curve_profile hr hA (measure_ne_top_of_subset hsub hfin) (hw.mono_set hsub)
  have hc := (profile_domination hf hhi (ratio_mem A)).trans (add_le_add_left hzero _)
  have hb : |refund (volume.real A) (delta A)| ≤ M := by
    rw [refund, abs_mul, abs_of_nonneg hlo]
    refine (mul_le_of_le_one_left (abs_nonneg _) hhi).trans ?_
    rw [← Real.norm_eq_abs]
    exact hM _ (ratio_mem A)
  exact (abs_add_le _ _).trans (add_le_add hc hb)

end JointEntropy.Ten.Comp
