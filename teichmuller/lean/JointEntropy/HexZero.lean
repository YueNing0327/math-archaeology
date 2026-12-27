import JointEntropy.HexSmallDefs
import JointEntropy.SeptRows

open MeasureTheory Set
namespace JointEntropy.Hex
open Grid.Refined (plan Fits capAt rawCharge)
variable {p z b : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

theorem h₁_eq (hp : 1 < p) (hz : 0 < z) : midShortH p z = H₁ p z := by
  have he := Real.rpow_pos_of_pos hz p
  rw [midShortH, midShortQ, midShortR, Real.rpow_neg (by positivity), H₁, sixH,
    ← show midShortGamma p = 1-1/p from rfl]
  have hγ : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  field_simp

theorem h₁_mem (hp : 1 < p) (hz : 0 < z) : H₁ p z ∈ Ioc (0:ℝ) 1 := by
  refine ⟨?_, (h₁_eq hp hz).symm.trans_le (Sept.h_mem hp hz).2⟩
  have hγ : 0 < (1:ℝ)-1/p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right _
    (Real.rpow_pos_of_pos hz p)) hγ)) (mul_pos hγ (Real.rpow_pos_of_pos hz p))

theorem g_nonneg (hp : 1 < p) (hz : 0 < z) : 0 ≤ g p z :=
  div_nonneg (sub_nonneg.mpr (h₁_mem hp hz).2) (h₁_mem hp hz).1.le

theorem coefficients_zero (hp : 1 < p) (hz : 0 < z) :
    Grid.Adaptive.D₀ plan 0 p z = D p z ∧ Grid.Adaptive.S plan 0 p z = S p z := by
  have hp0 := zero_lt_one.trans hp
  have hd : (z^p)^(1-1/p) = z^p/z := by
    rw [← Real.rpow_mul hz.le, mul_sub, mul_one,
      mul_one_div_cancel hp0.ne', Real.rpow_sub_one hz.ne']
  have hv := Real.rpow_pos_of_pos hz p
  have hq : 1/midShortQ p z = X p z/z := by
    rw [X, show 1+1/z^p = (1+z^p)/z^p by field_simp; ring,
      Real.div_rpow (by positivity) hv.le, hd, midShortQ, midShortR, midShortGamma,
      Real.rpow_neg (by positivity)]
    field_simp
  have hr : midShortR p z / midShortQ p z = 1/z^p := by
    have hr₀ : 0 < midShortR p z := by unfold midShortR; positivity
    rw [midShortQ]
    field_simp
  constructor
  · rw [Grid.Adaptive.D₀, ite_eq_left rfl, add_zero]
    rfl
  · rw [Grid.Adaptive.S, Grid.Adaptive.R₂, zero_mul, Real.zero_rpow hp0.ne', div_zero,
      add_zero, Real.one_rpow, mul_one, sub_div, hr, div_eq_mul_one_div _, hq, S]
    simp only [plan]
    ring

noncomputable def zeroBalance (p z b : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  1-areaPrice U I-H₁ p z*(1-areaPrice U (firstRowsAt 0.157 I))+
    D p z*b^2+S p z*(∫ y in U, height 0.157 (I y))

theorem zero_scale (hp : 1 < p) (hz : 0 < z) (he : Grid.Six.badWidth U I = b)
    (h : 0 ≤ zeroBalance p z b U I) :
    ∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧ Fits p (capAt plan η p z) K ∧
      0 ≤ Grid.Refined.planeBalance plan η p z K U I := by
  refine ⟨0,fun _ => 0,le_rfl,⟨continuous_const,rfl,?_⟩,?_⟩
  · intro u _ y hy
    simp only [capAt,zero_mul,Real.zero_rpow (zero_lt_one.trans hp).ne',div_zero] at hy
    rw [le_antisymm hy.2 hy.1]
    simp
  · obtain ⟨hd,hs⟩ := coefficients_zero hp hz
    unfold zeroBalance at h
    simpa only [Grid.Refined.planeBalance,hd,hs,h₁_eq hp hz,he,rawCharge,mul_zero,
      integral_zero,sub_zero] using h

end JointEntropy.Hex
