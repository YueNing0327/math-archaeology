import JointEntropy.HexDefs
import JointEntropy.PairDelta

/-! Shortening the equal-length prefix to the first height can only
decrease its missing portion. For the six-dimensional displacement,
the resulting ratio is bounded by 9, including null sections. -/

namespace JointEntropy.Hex
open MeasureTheory Set

variable {A : Set ℝ} {R : ℝ}

private theorem excess (hA : MeasurableSet A) (hfa : volume A ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (A \ Ioo 0 t) = volume.real (Ioo 0 t \ A) + (volume.real A-t) := by
  have h₁ := measureReal_inter_add_sdiff (measurableSet_Ioo (a := 0) (b := t)) hfa
  have h₂ := measureReal_inter_add_sdiff (s := Ioo 0 t) (μ := volume) hA measure_Ioo_lt_top.ne
  rw [inter_comm, Real.volume_real_Ioo_of_le ht, sub_zero] at h₂
  linarith only [h₁, h₂]

theorem missing_finite (hA : MeasurableSet A) (hfa : volume A ≠ ⊤) :
    let r := volume.real A
    let v := height 0.157 A
    let J := Ioo 0 (r-v)
    let m := volume.real (J \ A)
    volume.real (A \ J) = m+v ∧ 0 ≤ v ∧ 0 ≤ m ∧ m ≤ r-v ∧ m ≤ 9*v ∧ v ≤ r/2 := by
  intro r v J m
  let chargePlan : Pairing.Plan := ⟨0.157, 0, 0, by norm_num, le_rfl, le_rfl⟩
  have hr : 0 ≤ r := measureReal_nonneg
  have hc : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hf : 2*Real.log 2*v ∈ Icc (0:ℝ) (Real.log 2*r) := Pairing.delta_valid chargePlan hA hfa
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right hf.1 hc
  have hv' : v ≤ r/2 := (mul_le_mul_iff_right₀ hc).mp (by linarith only [hf.2])
  have ht : 0 ≤ r-v := by linarith only [hr,hv']
  refine ⟨?_, hv, measureReal_nonneg, ?_, ?_, hv'⟩
  · simpa only [r, sub_sub_cancel] using excess hA hfa ht
  · exact (measureReal_mono sdiff_subset measure_Ioo_lt_top.ne).trans_eq
      ((Real.volume_real_Ioo_of_le ht).trans (sub_zero _))
  · have hsub : J \ A ⊆ Ioo 0 r \ A :=
      sdiff_subset_sdiff_left (Ioo_subset_Ioo_right (sub_le_self _ hv))
    have he : volume.real (A \ Ioo 0 r) = volume.real (Ioo 0 r \ A) := by
      simpa only [r, sub_self, add_zero] using excess hA hfa hr
    have hm := Pairing.moved (P := chargePlan) (by norm_num [chargePlan]) hA hfa
    refine (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)).trans ?_
    rw [← he]
    refine ((le_min_iff.mp hm).2).trans ?_
    have hratio : 2*Real.log 2/0.157 ≤ 9 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.157)]
      linarith only [Real.log_two_lt_d9]
    exact mul_le_mul_of_nonneg_right hratio hv

theorem missing (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 R) :
    let r := volume.real A
    let v := height 0.157 A
    let J := Ioo 0 (r-v)
    let m := volume.real (J \ A)
    volume.real (A \ J) = m+v ∧ 0 ≤ v ∧ 0 ≤ m ∧ m ≤ r-v ∧ m ≤ 9*v ∧ v ≤ r/2 :=
  missing_finite hA (measure_ne_top_of_subset hs measure_Ioo_lt_top.ne)

/-- A null displacement forces equality with the initial interval modulo
Lebesgue-null sets; no connectedness of the original section is assumed. -/
theorem ae_first_of_zero (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 R)
    (hv : height 0.157 A = 0) :
    A =ᵐ[volume] Ioo 0 (volume.real A - height 0.157 A) := by
  let J := Ioo 0 (volume.real A - height 0.157 A)
  obtain ⟨he, _, hm, _, hm', _⟩ := missing hA hs
  have hj : volume.real (J \ A) = 0 := le_antisymm (hm'.trans_eq (by rw [hv, mul_zero])) hm
  have ha : volume.real (A \ J) = 0 := he.trans (by rw [hj, hv, add_zero])
  exact ae_eq_set.mpr ⟨(measureReal_eq_zero_iff (measure_ne_top_of_subset
    (sdiff_subset.trans hs) measure_Ioo_lt_top.ne)).mp ha,
    (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)).mp hj⟩

theorem verticalCost_row (A : Set ℝ) :
    verticalCost A = -Real.log (volume.real A) +
      2*Real.log 2*(height 0.157 A/volume.real A) := by
  rw [verticalCost_eq]
  ring

end JointEntropy.Hex
