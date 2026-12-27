import JointEntropy.SeptDefs
import JointEntropy.PairDelta

/-! The missing and excess lengths for the first layer, as in
seven-next-small.md §2. Shortening the equal-length prefix by v can
only decrease its missing portion. This also covers null sections. -/

namespace JointEntropy.Sept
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
    let v := height (1/6) A
    let J := Ioo 0 (r-v)
    let m := volume.real (J \ A)
    volume.real (A \ J) = m+v ∧ 0 ≤ v ∧ 0 ≤ m ∧ m ≤ r-v ∧ m ≤ A₀*v ∧ v ≤ r/2 := by
  intro r v J m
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
    refine ((le_min_iff.mp hm).2).trans_eq ?_
    change 2 * Real.log 2 / (1/6) * v = 12 * Real.log 2 * v
    ring

theorem missing (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 R) :
    let r := volume.real A
    let v := height (1/6) A
    let J := Ioo 0 (r-v)
    let m := volume.real (J \ A)
    volume.real (A \ J) = m+v ∧ 0 ≤ v ∧ 0 ≤ m ∧ m ≤ r-v ∧ m ≤ A₀*v ∧ v ≤ r/2 :=
  missing_finite hA (measure_ne_top_of_subset hs measure_Ioo_lt_top.ne)

end JointEntropy.Sept
