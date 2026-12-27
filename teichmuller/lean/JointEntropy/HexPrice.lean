import JointEntropy.HexReserveDefs
import JointEntropy.HexSlope

/-! The two additional slopes are supported on different half-lines. -/
open Set
namespace JointEntropy.Hex

theorem positive_flat {t : ℝ} (ht : t ≤ 0) : positiveSlope 2.0472 t = 0 := by
  rw [positiveSlope, max_eq_right (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)),
    min_eq_right (by norm_num)]

theorem negative_flat {t : ℝ} (ht : t ≤ 0) : sixNegativeSlope t = 0 := ite_eq_left ht

theorem price_deriv (t : ℝ) : HasDerivAt price (1+offset t) t := by
  have h := hasDerivAt_id' t
  have hp := positivePrice_hasDerivAt (by norm_num : (1:ℝ) ≤ 2.0472) t
  have hn := (sixNegative_deriv (-t)).comp t h.neg
  convert ((h.const_add 1).add hp).sub hn using 1
  · rfl
  · unfold offset
    ring

theorem price_extra (t : ℝ) : offset t ∈ Icc (0:ℝ) 1.0472 := by
  unfold offset
  rcases le_total t 0 with ht | ht
  · rw [positive_flat ht, zero_add]
    exact ⟨(sixNegativeSlope_mem _).1, (sixNegativeSlope_mem _).2.trans (by norm_num)⟩
  rw [negative_flat (neg_nonpos.mpr ht), add_zero]
  exact ⟨(positiveSlope_mem (by norm_num : (1:ℝ) ≤ 2.0472) t).1,
    (positiveSlope_mem (by norm_num : (1:ℝ) ≤ 2.0472) t).2.trans (by norm_num)⟩

theorem price_continuous : Continuous price :=
  continuous_iff_continuousAt.mpr fun t => (price_deriv t).continuousAt

theorem price_mono : Monotone price := by
  intro u v h
  exact sub_le_sub (add_le_add (add_le_add_right h 1) (positivePrice_mono (by norm_num) h))
    (sixNegative_mono (neg_le_neg h))

theorem price_zero : price 0 = 1 := by
  simp [price, sixNegative_of_nonpos (le_rfl : (0:ℝ) ≤ 0)]

theorem price_slope_le {u v : ℝ} (huv : u ≤ v) : price v - price u ≤ 2.0472*(v-u) := by
  rcases huv.eq_or_lt with h | h
  · simp [h]
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope price (fun t => 1+offset t) h
    price_continuous.continuousOn (fun u _ => price_deriv u)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact mul_le_mul_of_nonneg_right (by linarith only [(price_extra t).2]) (sub_nonneg.mpr h.le)

theorem price_le_exp (u : ℝ) : price u ≤ Real.exp u := by
  unfold price
  linarith only [positivePrice_le_exp (by norm_num : (1:ℝ) ≤ 2.0472) u, sixNegative_nonneg (-u)]

theorem abs_price_le (u : ℝ) : |price u| ≤ 1+3*|u| := by
  rw [abs_le]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    constructor <;> linarith only [h, price_zero, price_mono h, price_slope_le h]
  rw [abs_of_nonneg h]
  constructor <;> linarith only [h, price_zero, price_mono h, price_slope_le h]

end JointEntropy.Hex
