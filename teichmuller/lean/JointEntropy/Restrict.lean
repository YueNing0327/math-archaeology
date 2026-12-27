import JointEntropy.Prefix
import JointEntropy.Allocation

/-! Restriction to a finite column window does not change the height or
the column entropy of a bounded family. Prefixes extending beyond the window
can be clipped without increasing their cost. -/

noncomputable section

open MeasureTheory Set Function

namespace JointEntropy

variable {ρ R : ℝ} {u : ℝ → ℝ}

theorem prefixHeight_restrict (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    (hsupp : ∀ x ∉ Ioo 0 R, u x = 0) :
    prefixHeight volume ρ initialRow u =
      prefixHeight (volume.restrict (Ioo 0 R)) ρ initialRow u := by
  apply le_antisymm
  · refine le_ciInf fun s => ?_
    let r : Ici (0 : ℝ) := ⟨min s.val R, le_min s.property hR⟩
    refine (prefixHeight_le hρ initialRow_mem hu01 r).trans_eq ?_
    have hzero : ∀ x ∉ Ioo 0 R, diffCost (1/2) ρ (u x) (initialRow r x) = 0 := by
      intro x hx
      have hxr : x ∉ Ioo 0 r.val := fun h =>
        hx ⟨h.1, h.2.trans_le (min_le_right s.val R)⟩
      simp [diffCost, hsupp x hx, initialRow, rowIndicator, hxr]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have he : initialRow r x = initialRow s x := by
      simp [initialRow, rowIndicator, r, indicator, lt_min_iff, hx.2]
    simp only [he]
  · have hs : support u ⊆ Ioo 0 R :=
      fun x hx => by_contra fun h => hx (hsupp x h)
    have hi : Integrable u volume := by
      refine (integrableOn_iff_integrable_of_support_subset hs).mp ?_
      refine Integrable.of_bound hu.aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hu01 x).1]
      exact (hu01 x).2
    refine le_ciInf fun s => ?_
    refine (prefixHeight_le hρ initialRow_mem hu01 s).trans ?_
    apply setIntegral_le_integral
      (diffCost_integrable hi (initialRow_integrable s) hu01 (initialRow_mem s))
    filter_upwards with x
    have h := initialRow_mem s x
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hu01 x).1 (sub_nonneg.mpr h.2)))
      (mul_nonneg hρ (mul_nonneg h.1 (sub_nonneg.mpr (hu01 x).2)))

/-- Bounded-row version of the actual length formula in paths.md §1. -/
theorem bounded_displacement_div {A : Set ℝ} (hA : MeasurableSet A)
    (hR : 0 ≤ R) (hsub : A ⊆ Ioo 0 R) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    (⨅ i : Ici (0 : ℝ), c * volume.real (A \ Ioo 0 i.val) +
      d * volume.real (Ioo 0 i.val \ A)) / (2 * c) =
      prefixHeight (volume.restrict (Ioo 0 R)) (d / (2 * c)) initialRow (rowIndicator A) := by
  have ha := measure_ne_top_of_subset hsub (measure_Ioo_lt_top (μ := volume)).ne
  rw [displacement_div_eq_prefixHeight hA ha hc d]
  exact prefixHeight_restrict (by positivity) hR (measurable_const.indicator hA)
    (rowIndicator_mem A) fun _ hx => indicator_of_notMem (mt (@hsub _) hx) _

theorem entropy_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {δ : Measure Y} {S : Set X} {f : Y → X → ℝ}
    (hsupp : ∀ y x, x ∉ S → f y x = 0) :
    entropy μ (occ δ f) = entropy (μ.restrict S) (occ δ f) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [occ, hsupp _ x hx]

end JointEntropy
