import JointEntropy.HexLargeDefs

/-! Prices per bad row. L is the full remaining horizontal fraction.
The reserve P and the two column weights can be rounded down. -/
open Set
namespace JointEntropy.Hex

structure Allocation (b L P a m md mg J e : ℝ) : Prop where
  hb : b ∈ Ioc (0:ℝ) 1
  hL : 0 ≤ L
  hP : P ∈ Icc 0 (L*(1-b))
  ha : a ≤ L-P
  hm : m ≤ b*md
  hJ : J ∈ Icc 0 (-2*L*Real.log b+2*mg*(1-b))
  he : 0 ≤ e
  fee : e*(1-b)*(1+2*ρ) ≤ P-ρ*J

theorem column_joint {b L P a m md mg J e s u : ℝ}
    (h : Allocation b L P a m md mg J e) (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    b*(diffCost (J/2) P u s + reward a m u) ≤
      L*H ((1-b)*s+b*u) + bonus b md mg s u := by
  have hc := column_weighted (J := J-2*mg*(1-b)) (Ioc_subset_Icc_self h.hb) hu hs h.hL
    (by linarith only [h.hJ.2]) h.hP.2 h.ha h.hP.1
  unfold diffCost reward bonus
  linarith only [hc,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.hm (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))) h.hb.1.le]

end JointEntropy.Hex
