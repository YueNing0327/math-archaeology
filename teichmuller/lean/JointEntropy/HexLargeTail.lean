import JointEntropy.HexLargeTailWindow
import JointEntropy.HexTailCoeffs

/-! Six-large §4.2: the same physical scale and the all-power kernel
are used on both sides of the half-width breakpoint. -/
open Set
namespace JointEntropy.Hex

theorem tall_tail {p z b : ℝ} (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hz : 20 ≤ z) (hb : b ∈ Ioc (0:ℝ) 1) : Large p z b := by
  have hp' : 1 < p := by linarith only [hp.1]
  have hz' : 0 < z := by linarith only [hz]
  obtain ⟨hh,ha,h₀,hD,hs,hend,hL,hN⟩ := tail_coeffs hp hz
  have hbase (l : ℝ) :
      Backing p z l (1-midShortH p z) 0.87 (wideD 0.48 p z) (wideS 0.48 p z) 0.865 0.62 0 := by
    refine ⟨⟨0.48, false, 0, 0.623, 0.69, by norm_num, Or.inl ⟨rfl,rfl,rfl,rfl⟩,
      Or.inl rfl, le_rfl, hD.2, le_rfl, ?_⟩, hh, le_rfl, h₀, hL⟩
    have hw := weight_nonneg false hp' hz' (by norm_num : (0:ℝ) ≤ 0.48)
    rw [mul_zero, min_eq_right (mul_nonneg (by norm_num) hw), mul_zero, add_zero]
    exact hN
  rcases le_total b (1/2) with h | h
  · exact (tail_left_window ha hD hs).sound (hbase 0) hp' hz' ⟨hb.1.le,h⟩ hb.1
  · exact (tail_right_window ha hD hend).sound (hbase (1/2)) hp' hz' ⟨h,hb.2⟩ hb.1

end JointEntropy.Hex
