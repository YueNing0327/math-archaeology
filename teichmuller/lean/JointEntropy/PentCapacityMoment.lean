import JointEntropy.SitePairGrid
import JointEntropy.SiteMoment
import JointEntropy.GridInvoice
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
variable {S : Set ℝ} {t : ℝ}
def lineB (S : Set ℝ) := (∫ x in S, x) + (volume.real S)^2/2
theorem lint (h : S ⊆ Ioo (0:ℝ) 1) : IntegrableOn (fun x => x) S :=
  continuous_id'.integrableOn_Icc.mono_set (h.trans Ioo_subset_Icc_self)
theorem cint (h : S ⊆ Ioo (0:ℝ) 1) (a : ℝ) : IntegrableOn (fun _ => a) S :=
  integrableOn_const (measure_ne_top_of_subset h measure_Ioo_lt_top.ne)
theorem floorMoment (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1)
    (h : ∀ x ∈ S, t ≤ x) : t*volume.real S + (volume.real S)^2/2 ≤ ∫ x in S, x := by
  let r := t + volume.real S
  let R := Ico t r
  have hr : t ≤ r := le_add_of_nonneg_right measureReal_nonneg
  have hR : MeasurableSet R := measurableSet_Ico
  have hi : IntegrableOn (fun x : ℝ => x) R := continuous_id'.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hc : IntegrableOn (fun _ => r) R := integrableOn_const measure_Ico_lt_top.ne
  have he : (∫ x in S, r-x) ≤ ∫ x in R, r-x := by
    rw [← integral_indicator hm, ← integral_indicator hR]
    refine integral_mono (((cint hs r).sub (lint hs)).integrable_indicator hm)
      ((hc.sub hi).integrable_indicator hR) ?_
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      by_cases hy : x ∈ R
      · rw [indicator_of_mem hy]
      rw [indicator_of_notMem hy]
      exact sub_nonpos.mpr (le_of_not_gt fun hh => hy ⟨h x hx,hh⟩)
    rw [indicator_of_notMem hx]
    exact indicator_nonneg (s := R) (fun _ hy => sub_nonneg.mpr hy.2.le) x
  have hv : volume.real R = volume.real S := by rw [Real.volume_real_Ico_of_le hr]; unfold r; ring
  have hi' : (∫ x in R, x) = (r^2-t^2)/2 := by
    rw [setIntegral_congr_set (Ico_ae_eq_Ioc), ← intervalIntegral.integral_of_le hr, integral_id]
  rw [integral_sub (cint hs r) (lint hs),integral_sub hc hi,setIntegral_const,setIntegral_const,
    hv,hi',smul_eq_mul] at he
  unfold r at he
  linarith only [he]
theorem ceilMoment (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1)
    (h : ∀ x ∈ S, x ≤ t) : lineB S ≤ t*volume.real S := by
  let r := t - volume.real S
  let R := Ioc r t
  have hr : r ≤ t := sub_le_self _ measureReal_nonneg
  have hR : MeasurableSet R := measurableSet_Ioc
  have hi : IntegrableOn (fun x : ℝ => x) R := continuous_id'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ => r) R := integrableOn_const measure_Ioc_lt_top.ne
  have he : (∫ x in S, x-r) ≤ ∫ x in R, x-r := by
    rw [← integral_indicator hm, ← integral_indicator hR]
    refine integral_mono (((lint hs).sub (cint hs r)).integrable_indicator hm)
      ((hi.sub hc).integrable_indicator hR) ?_
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      by_cases hy : x ∈ R
      · rw [indicator_of_mem hy]
      rw [indicator_of_notMem hy]
      exact sub_nonpos.mpr (le_of_not_gt fun hh => hy ⟨hh,h x hx⟩)
    rw [indicator_of_notMem hx]
    exact indicator_nonneg (s := R) (fun _ hy => sub_nonneg.mpr hy.1.le) x
  have hv : volume.real R = volume.real S := by rw [Real.volume_real_Ioc_of_le hr]; unfold r; ring
  have hi' : (∫ x in R, x) = (t^2-r^2)/2 := by
    rw [← intervalIntegral.integral_of_le hr, integral_id]
  rw [integral_sub (lint hs) (cint hs r),integral_sub hi hc,setIntegral_const,setIntegral_const,
    hv,hi',smul_eq_mul] at he
  unfold r at he
  unfold lineB
  linarith only [he]
end JointEntropy.Grid.PentCapacity
