import JointEntropy.PentProjectionDefs

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


theorem density_nonneg (hp : 1 < p) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ density p s := by
  have hp0 := zero_lt_one.trans hp
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)) hp0.le)
    (sub_nonneg.mpr hp.le)) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)

theorem integrable_cap (hp : 1 < p) (v : ℝ) :
    IntegrableOn (fun s => min s v * density p s) (Ioo (0:ℝ) 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
    (show -1 < p-2 by linarith)).comp_sub_left 1
  rw [sub_self,sub_zero] at h
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((h.const_mul ((1-1/p)*p*(p-1))).continuousOn_mul
      (show ContinuousOn (fun s => min s v) _ from (continuous_id'.min continuous_const).continuousOn))).mono_set
        Ioo_subset_Ioc_self

theorem integral_cap (hp : 1 < p) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ s in Ioo (0:ℝ) 1, min s v * density p s) = ω p v := by
  let a := 1-v
  have ha : 0 ≤ a := sub_nonneg.mpr hv.2
  have ha1 : a ≤ 1 := sub_le_self _ hv.1
  have hp0 := zero_lt_one.trans hp
  have hp1 : -1 < p-1 := by linarith
  have hp2 : -1 < p-2 := by linarith
  have h (u w : ℝ) : IntervalIntegrable (fun z => min (1-z) v * z^(p-2)) volume u w :=
    (intervalIntegral.intervalIntegrable_rpow' hp2).continuousOn_mul (by fun_prop)
  have he : (∫ s in Ioo (0:ℝ) 1, min s v * density p s) =
      (1-1/p)*p*(p-1) * ∫ z in (0:ℝ)..1, min (1-z) v * z^(p-2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun z => min (1-z) v * z^(p-2)) 1
    simp only [sub_sub_cancel,sub_self,sub_zero] at he
    rw [← he, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ => by unfold density; ring
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals (h 0 a) (h a 1)]
  have hlo : (∫ z in (0:ℝ)..a, min (1-z) v * z^(p-2)) = v * ∫ z in (0:ℝ)..a, z^(p-2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le ha] at hz
    rw [min_eq_right (by unfold a at hz; linarith only [hz.2] : v ≤ 1-z)]
  have hhi : (∫ z in a..1, min (1-z) v * z^(p-2)) =
      (∫ z in a..1, z^(p-2)) - ∫ z in a..1, z^(p-1) := by
    rw [← intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hp2)
      (intervalIntegral.intervalIntegrable_rpow' hp1)]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le ha1] at hz
    rw [min_eq_left (by unfold a at hz; linarith only [hz.1] : 1-z ≤ v),
      show p-1 = p-2+1 by ring,Real.rpow_add_one' (ha.trans hz.1) (by linarith)]
    ring
  have hp1n : p-1 ≠ 0 := by linarith
  have hpow : a^(p-1)*a = a^p := by
    rw [← Real.rpow_add_one' ha (by linarith),sub_add_cancel]
  rw [hlo,hhi,integral_rpow (.inl hp2),integral_rpow (.inl hp2),integral_rpow (.inl hp1),
    show p-2+1=p-1 by ring,sub_add_cancel,Real.zero_rpow hp1n,
    Real.one_rpow,Real.one_rpow,ω,← hpow]
  change _ = (1-1/p)*(1-a^(p-1)*a)
  field_simp
  unfold a
  ring

end JointEntropy.Grid.PentProjection
