import JointEntropy.CompSupermod
import JointEntropy.CompContinuum
import JointEntropy.CompMotion
import JointEntropy.CompClip
import JointEntropy.CompRefund
import JointEntropy.MidShortPlane

/-! Compression with frozen vertical labels, for arbitrary bounded
measurable sheets. Labels are integrable against row mass only. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace JointEntropy
namespace Comp

variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem frozen_sort {w : ℝ → ℝ} (hr : 9 ≤ r) (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hw : Measurable w)
    (hi : Integrable (fun y => volume.real (I y)*w y) (volume.restrict U)) :
    (∫ x, total r w (transverse U I x)) ≤
      ∫ x, total r w (transverse U (bottomRows I) x) := by
  have hi' : Integrable (fun y => volume.real (bottomRows I y)*w y) (volume.restrict U) := by
    simp_rw [bottom_length]
    exact hi
  have hu : volume U ≠ ⊤ := measure_ne_top_of_subset hUs measure_Ioo_lt_top.ne
  apply le_of_tendsto_of_tendsto (clip_limit hr hU hS hUs hR hs hI hw hi)
    (clip_limit hr hU hS hUs hR (bottom_bounded hR hs) (bottom_graph hI) hw hi')
  apply Eventually.of_forall
  intro n
  have hwi := clip_integrable (U := U) hw n
  apply continuum_sort hr hU hS hUs hR hs hI (clip_measurable hw n) hwi
  intro A B hA hB hAU hBU
  exact total_supermod hr hA hB (measure_ne_top_of_subset hAU hu)
    (measure_ne_top_of_subset hBU hu) (hwi.mono_set hAU) (hwi.mono_set hBU)

theorem cost_refund (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∫ x, cost (transverse U (bottomRows I) x)) - (∫ x, cost (transverse U I x)) ≤
      1.45 * (∫ y in U, height 0.173 (I y)) := by
  let A := transverse U I
  let B := transverse U (bottomRows I)
  have hA (x : ℝ) : MeasurableSet (A x) := hU.inter (measurable_prodMk_right hI)
  have hB (x : ℝ) : MeasurableSet (B x) := hU.inter (measurable_prodMk_right (bottom_graph hI))
  have hfa (x : ℝ) : volume (A x) ≠ ⊤ :=
    measure_ne_top_of_subset (fun y hy => hUs hy.1) measure_Ioo_lt_top.ne
  have hfb (x : ℝ) : volume (B x) ≠ ⊤ :=
    measure_ne_top_of_subset (fun y hy => hUs hy.1) measure_Ioo_lt_top.ne
  obtain ⟨ha,hb,hc,he,hm⟩ := motion hU hR hs hI
  have h₁ := cost_integrable_area hU hS hUs hR hs hI
  have h₂ := cost_integrable_area hU hS hUs hR (bottom_bounded hR hs) (bottom_graph hI)
  have hle := integral_mono (h₂.sub h₁) (((hb.sub ha).const_mul upper).add (hc.const_mul midIn))
    (fun x => cost_change (hA x) (hB x) (hfa x) (hfb x))
  erw [integral_sub h₂ h₁, integral_add ((hb.sub ha).const_mul upper) (hc.const_mul midIn),
    integral_const_mul, integral_const_mul, integral_sub hb ha, he, sub_self, mul_zero, zero_add] at hle
  exact hle.trans (mid_removed_bound (integral_nonneg fun _ =>
    (height_at_bounds (by norm_num) _).1) hm)

end Comp

variable {r R S p z b : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

/-- The complete frozen-label comparison for d = .173. -/
theorem mid_compression
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hr : 9 ≤ r) :
    compressionGap r U I ≤ 0 := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  obtain ⟨hw,hi⟩ := mid_vertical_data (D := U) hR hs hI
  have hi' : Integrable (fun y => volume.real (bottomRows I y)*midVerticalCost (I y))
      (volume.restrict U) := by
    simp_rw [bottom_length]
    exact hi
  have h := Comp.frozen_sort hr hU hS hUs hR hs hI hw hi
  rw [(Comp.total_area hr hU hS hUs hR hs hI hw hi).2.2.2,
    (Comp.total_area hr hU hS hUs hR (bottom_bounded hR hs) (bottom_graph hI) hw hi').2.2.2] at h
  change midAreaPrice r U I + _ ≤ frozenPrice r U I + _ at h
  unfold compressionGap
  linarith only [h, Comp.cost_refund hU hS hUs hR hs hI]

/-- Both heights, all positive relative prices, original corrected lengths
and the actual bad class. Neither a numerical nor a sorting premise. -/
theorem mid_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hz : 0 < z)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b) :
    0 ≤ midPlaneBalance r p b (midShortH p z) (midShortH₂ p z)
      (midShortD p z) (midShortS p z) U I :=
  mid_plane_of_compression hU hlen hS hUs hR hs hI hr hp hz he
    (mid_compression hU hlen hS hUs hR hs hI hr)

theorem mid_plane_endpoint {n : ℕ} (hn : 11 ≤ n)
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hz : 0 < z) :
    let p := Teichmuller.R n
    let b := (volume.restrict U).real {y | 0 < height 0.173 (I y)}
    0 ≤ midPlaneBalance ((n:ℝ)-2) p b (midShortH p z) (midShortH₂ p z)
      (midShortD p z) (midShortS p z) U I := by
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  exact mid_plane hU hlen hS hUs hR hs hI (by linarith only [hn'])
    (Ico_subset_Icc_self (Teichmuller.mid_range hn)) hz rfl

end JointEntropy

