import JointEntropy.TenFrozen

/-! Pay only on the removed set. The cross cost of the retained part
is charged at incremental rate 0.431, not 1.431, after cancellation. -/
open MeasureTheory Set
namespace JointEntropy.Ten

theorem frozen_split {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {F G W T T' P : X → ℝ} (hm : ν ≤ μ)
    (hf : Integrable F μ) (hg : Integrable G ν) (hw : Integrable W μ)
    (ht : Integrable T μ) (ht' : Integrable T' ν) (hp : Integrable P ν)
    (hrem : ∀ x, F x ≤ W x - T x)
    (hkeep : ∀ᵐ x ∂ν, F x - G x ≤ P x + 1.431*(T' x - T x)) :
    (∫ x, F x ∂μ) - (∫ x, G x ∂ν) ≤
      (∫ x, W x ∂μ) - (∫ x, W x ∂ν) + (∫ x, P x ∂ν) +
      0.431*(∫ x, T' x - T x ∂ν) + ((∫ x, T' x ∂ν) - ∫ x, T x ∂μ) := by
  have hn : 0 ≤ᵐ[μ] (fun x => W x - T x - F x) :=
    .of_forall fun x => sub_nonneg.mpr (hrem x)
  have hd := integral_mono_measure hm hn ((hw.sub ht).sub hf)
  have hfv := hf.mono_measure hm
  have htv := ht.mono_measure hm
  have hwv := hw.mono_measure hm
  erw [integral_sub (hwv.sub htv) hfv, integral_sub (hw.sub ht) hf, integral_sub hwv htv,
    integral_sub hw ht] at hd
  have hs := integral_mono_ae (hfv.sub hg) (hp.add ((ht'.sub htv).const_mul 1.431)) hkeep
  erw [integral_sub hfv hg, integral_add hp ((ht'.sub htv).const_mul 1.431),
    integral_const_mul, integral_sub ht' htv] at hs
  rw [integral_sub ht' htv]
  linarith only [hd, hs]

variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem frozen_integrable
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hr : admissible r) :
    Integrable (frozenTerm r U I) (sheet U (bottomRows I)) := by
  have hm := bottom_graph hI
  have hk := bottom_bounded hR hs
  obtain ⟨_, _, hi, _⟩ := mid_row_geometry (δ := volume.restrict U) hR hk hm
  have h1 := (lift_by_rows (D := U) (w := fun _ => 1) hm hk measurable_const
    (by simpa only [mul_one] using hi)).1
  obtain ⟨hv,hvi⟩ := mid_vertical_data (D := U) hR hs hI
  have hvi' := (lift_by_rows hm hk hv (by simp_rw [bottom_length]; exact hvi) (D := U)).1
  have hT := (mid_cross_data hU hS hUs hR hk hm).2.1
  have hw := hvi'.sub hT
  refine (h1.add (hw.abs.const_mul 3)).mono'
    ((price_continuous hr).comp_aestronglyMeasurable hw.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_price_le hr _

end JointEntropy.Ten
