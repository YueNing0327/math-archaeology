import JointEntropy.TenDelete
import JointEntropy.TenDeleteBudget
import JointEntropy.MidKernel
import JointEntropy.TenProjection

/-! All heights of the dimension-ten physical plane problem. The short-height
remainder is displayed as a difference of two concrete sheet integrals.
It is NOT assumed that the original price is supermodular. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten

def compressionGap (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  midAreaPrice r U I - frozenPrice r U I - 1.38*(∫ y in U, height 0.173 (I y))

variable {r R S z p b : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

private theorem original_eq (A : Set ℝ) :
    1-volume.real A*removedCost A =
      psi (volume.real A) - volume.real A * positivePrice 1.431
        (2*Real.log 2*height 0.173 A/volume.real A - Real.log (volume.real A)) -
        2*Real.log 2*height 0.173 A := by
  have h : volume.real A * midVerticalCost A =
      -volume.real A * Real.log (volume.real A) + 2*Real.log 2*height 0.173 A :=
    corrected_section_at (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173) A
  rw [← mid_verticalCost_eq, psi, removedCost]
  linarith only [h]

private theorem short_account {w h g h₂ D b s c t A B E V O W : ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ 1-h) (hh₂ : 0 ≤ h₂)
    (ho : E + O ≤ 1-A) (hc : c*V ≤ E)
    (hd : g - B ≤ W + (1+0.173+1.867*0.431)*V) (ht : t ≤ 5.21*V)
    (hJ : w = h*(1+0.173+1.867*0.431+1.38)+5.21*h₂)
    (hr : 0 ≤ D*b^2 + (1-h)*O - h*W + (s-w+(1-h)*c)*V) :
    0 ≤ 1 - A - h*(1-B) + D*b^2 - h₂*t + s*V + h*(A-g-1.38*V) := by
  rw [hJ] at hr
  linarith only [hr, mul_le_mul_of_nonneg_left (add_le_add_left hc O |>.trans ho) ha,
    mul_le_mul_of_nonneg_left hd hh, mul_le_mul_of_nonneg_left ht hh₂]

/-- The normalized low-height inequality, with the exact remainder.
All p,z,b checks, endpoint comparisons and estimates for the deletion
are already performed. There is no compression premise in this lemma. -/
theorem mid_short_error
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : admissible r) (hp : p ∈ Icc (6.208:ℝ) 6.21) (hz : z ∈ Ioc (0:ℝ) 2.05)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b) :
    0 ≤ midPlaneBalance r p b (midShortH p z) (midShortH₂ p z)
      (midShortD p z) (midShortS p z) U I + midShortH p z * compressionGap r U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hp' : p ∈ Ioc (1:ℝ) 6.21 := ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  have hbudget (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :=
    (mid_budget_ten hp z hz.1 t ht).1 hz.2
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨hh,hh₂,_⟩ := mid_physical_signs hp'.1 hz.1
  obtain ⟨hh',hh₂',_⟩ := mid_coefficients_eq hp'.1 hz.1
  rw [← hh'] at hh
  rw [← hh₂'] at hh₂
  obtain ⟨_,hm,_,hv,_,hvl⟩ := mid_row_geometry (δ := volume.restrict U) hR hs hI
  have ht := mid_kernel_height hm hv (fun y => (hvl y).1) hp' he
  have hd := mid_delete hU hS hUs hR hs hI hr
  have ha := (hbudget 1 (by norm_num)).1
  rcases hb.1.eq_or_lt with h0|hb0
  · subst h0
    have hnull : ∀ᵐ y ∂volume.restrict U, height 0.173 (I y) = 0 := by
      have hzero := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
      have hz' : ∀ᵐ y ∂volume.restrict U, ¬ 0 < height 0.173 (I y) :=
        ae_iff.mpr (by simpa using hzero)
      filter_upwards [hz'] with y hy
      exact le_antisymm (not_lt.mp hy) (hvl y).1
    have hV : (∫ y in U, height 0.173 (I y)) = 0 := integral_eq_zero_of_ae hnull
    have hW : (∫ y in U, deleteBill (I y)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hnull] with y hy
      simp [deleteBill, hy, prefixGap]
    have hA := mid_projection hU hlen hS hUs hR hs hI hr
    dsimp only at hA
    rw [he] at hA
    rw [hW, hV] at hd
    rw [hV] at ht
    unfold midPlaneBalance compressionGap
    dsimp only
    rw [hV]
    linarith only [mul_le_mul_of_nonneg_left hA ha.le,
      mul_le_mul_of_nonneg_left hd hh, mul_le_mul_of_nonneg_left ht hh₂]
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hb0,hb.2⟩
  have hc := mid_precap hU hS hUs hR hs hI hp' hb' he
  have ho := mid_area_original_le hU hS hUs hR hs hI hr
  dsimp only at ho
  simp_rw [← original_eq] at ho
  have hw := mid_delete_budget hR hs hI hp'.1 hz.1 he hb' (hbudget _ hb')
  exact short_account (w := midShortJ p z 0.431 1.38) hh ha.le hh₂ ho hc hd ht rfl hw

/-- Conditional solely on the frozen-label comparison on this sheet, not
on a price test for any height. The tall part needs no comparison at all. -/
theorem mid_plane_of_compression
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : admissible r) (hp : p ∈ Icc (6.208:ℝ) 6.21) (hz : 0 < z)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b)
    (hcomp : compressionGap r U I ≤ 0) :
    0 ≤ midPlaneBalance r p b (midShortH p z) (midShortH₂ p z)
      (midShortD p z) (midShortS p z) U I := by
  have hp' : 1 < p := by linarith only [hp.1]
  obtain ⟨hh,hh₂,hD,hs'⟩ := mid_coefficients_eq hp' hz
  rcases le_total z 2.05 with hw|hw
  · have hh0 : 0 ≤ midShortH p z := (mid_physical_signs hp' hz).1.trans hh.ge
    exact (mid_short_error hU hlen hS hUs hR hs hI hr hp ⟨hz,hw⟩ he).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh0 hcomp))
  rw [hh,hh₂,hD,hs']
  exact mid_tall_plane hU hlen hS hUs hR hs hI hr hp hw he

end JointEntropy.Ten
