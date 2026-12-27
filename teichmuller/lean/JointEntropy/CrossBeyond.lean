import JointEntropy.CrossLineDefs
import JointEntropy.CrossAngle

/-! The part of a long track above the unit cutoff alone pays the angular
charge after the retained rebate. The point at 1 has zero measure. -/
namespace JointEntropy.Cross
open Set MeasureTheory

variable {I : Set ℝ} {b p z c : ℝ}

theorem rescue_nonneg (h : Track I) (hb : 0 < b) (hc : c ≤ 1) : 0 ≤ rescue b I z c := by
  refine setIntegral_nonneg (measurableSet_Ioo.diff h.meas) ?_
  intro w hw
  have hw' : w ≤ 1 := hw.1.2.le.trans hc
  exact sub_nonneg.mpr (max_le (by norm_num [γ])
    (sub_le_self _ (div_nonneg (by linarith only [hw']) hb.le)))

private theorem track_length (h : Track I) :
    volume.real I = 1 + volume.real (I ∩ Ioi 1) - holes I 1 := by
  have h₀ := measureReal_inter_add_sdiff (μ := volume) (s := Ioo (0:ℝ) 1)
    h.meas measure_Ioo_lt_top.ne
  have h₁ := measureReal_inter_add_sdiff (t := Ioc (0:ℝ) 1) measurableSet_Ioc h.finite
  have hsub : I \ Ioc 0 1 = I ∩ Ioi 1 := by
    ext y
    exact ⟨fun hy => ⟨hy.1, not_le.mp (fun hle => hy.2 ⟨h.sub hy.1, hle⟩)⟩,
      fun hy => ⟨hy.1, fun hy' => hy.2.not_ge hy'.2⟩⟩
  have he : volume.real (I ∩ Ioo 0 1) = volume.real (I ∩ Ioc 0 1) :=
    measureReal_congr (Filter.EventuallyEqSet.rfl.inter Ioo_ae_eq_Ioc)
  rw [hsub, ← he] at h₁
  rw [inter_comm, Real.volume_real_Ioo_of_le zero_le_one] at h₀
  unfold holes
  linarith only [h₀,h₁]

private theorem integral_tail (I : Set ℝ) (r : ℝ) (hc : c ≤ 1) :
    (∫ y in I ∩ Ioi c, if 1 < y then r else 0) = volume.real (I ∩ Ioi 1)*r := by
  have e : (fun y : ℝ => if 1 < y then r else 0) = (Ioi 1).indicator (fun _ => r) := by
    ext y
    by_cases hy : 1 < y
    · rw [indicator_of_mem (show y ∈ Ioi 1 from hy), ite_eq_left hy]
    · rw [indicator_of_notMem (show y ∉ Ioi 1 from hy), ite_eq_right hy]
  rw [e, setIntegral_indicator measurableSet_Ioi, inter_assoc,
    inter_eq_right.mpr (Ioi_subset_Ioi hc), setIntegral_const, smul_eq_mul]

private theorem long_portion (hs : 1 < volume.real I) (hc : c ≤ 1) :
    portion b I z c = volume.real (I ∩ Ioi 1) *
      (b / volume.real I + 2*Real.sqrt ((1 + volume.real (I ∩ Ioi 1))/b) - 3) := by
  simp only [portion, allowance, ite_eq_right hs.not_ge, zero_add]
  exact integral_tail _ _ hc

private theorem holes_paid (h : Track I) (hb : 0 < b) (hs : 1 < volume.real I)
    (hz : 0 ≤ z) (hc : c ≤ 1) :
    holes I 1 ≤ z + rescue b I z c + portion b I z c + rebate b z := by
  have hh := track_length h
  have hd : holes I 1 ∈ Icc 0 (volume.real (I ∩ Ioi 1)) :=
    ⟨measureReal_nonneg, by linarith only [hh,hs]⟩
  have hcost := long_line hb measureReal_nonneg hd hh
  rw [long_portion hs hc, rebate]
  linarith only [hcost, rescue_nonneg (z := z) h hb hc, min_le_left z b, hz, hb]

/-- Minimum-coordinate §3 for lines longer than 1. No boundedness of the
track beyond finite measure is needed. -/
theorem beyond (h : Track I) (hp : p ∈ Ioc (1:ℝ) P) (hb : b ∈ Ioc (0:ℝ) 0.71)
    (hs : 1 < volume.real I) (hz : z ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc z 1) :
    angle p I ≤ z + rescue b I z c + portion b I z c + rebate b z :=
  (angle_cap h hp).2.trans (holes_paid h hb.1 hs hz.1 hc.2)

end JointEntropy.Cross
