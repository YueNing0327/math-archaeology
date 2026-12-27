import JointEntropy.HexLargeDefs
import JointEntropy.SixAbsorb

/-! six-large §1 (2). Bound the unused part of the positive premium
before splitting the column into its good and bad populations. Only
the actual corrected length must be positive, not each occupancy. -/

namespace JointEntropy.Hex
open Set

variable {md mg b g u L ξ : ℝ}

private theorem premium_base (hL : 0 < L) (hL' : L ≤ 1) (hξ : ξ ≤ Real.log 2.0472) :
    positivePrice 2.0472 (ξ + Real.log L) ≤ L*positivePrice 2.0472 ξ := by
  have hF : (1:ℝ) ≤ 2.0472 := by norm_num
  rcases le_or_gt (ξ + Real.log L) 0 with h|h
  · rw [positivePrice, ite_eq_left h]
    exact mul_nonneg hL.le (positivePrice_nonneg hF ξ)
  have hp : 0 < ξ := by linarith only [h, Real.log_nonpos hL.le hL']
  refine (positivePrice_le_exp hF _).trans ?_
  rw [Real.exp_add, Real.exp_log hL, positivePrice, ite_eq_right hp.not_ge, ite_eq_left hξ]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hL)
  rw [Real.log_inv] at he
  linarith only [mul_le_mul_of_nonneg_left he hL.le, mul_inv_cancel₀ hL.ne',
    mul_nonneg (sub_nonneg.mpr hL') h.le]

private theorem premium_join :
    0.32 ≤ positivePrice 2.0472 (Real.log 2.0472) ∧
      positivePrice 2.0472 (Real.log 2.0472) = 2.0472 - 1 - Real.log 2.0472 := by
  have hp : 0 < Real.log 2.0472 := Real.log_pos (by norm_num)
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2.0472/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at he
  rw [positivePrice, ite_eq_right hp.not_ge, ite_eq_left le_rfl, Real.exp_log (by norm_num)]
  exact ⟨by linarith only [he, Real.log_two_lt_d9], rfl⟩

/-- Above the join the unshifted price grows at the maximal slope.
Hence the gap is bounded below by its value at the join. -/
private theorem premium_loss (hL : 0 < L) (hL' : L ≤ 1) (ξ : ℝ) :
    positivePrice 2.0472 (ξ + Real.log L) ≤
      positivePrice 2.0472 ξ - min (positivePrice 2.0472 ξ) 0.32 * (1-L) := by
  rcases le_or_gt ξ (Real.log 2.0472) with h|h
  · linarith only [premium_base hL hL' h,
      mul_le_mul_of_nonneg_right (min_le_left (positivePrice 2.0472 ξ) 0.32) (sub_nonneg.mpr hL')]
  have hp : 0 < ξ := (Real.log_pos (by norm_num)).trans h
  have he : positivePrice 2.0472 ξ =
      positivePrice 2.0472 (Real.log 2.0472) + (2.0472-1)*(ξ-Real.log 2.0472) := by
    rw [premium_join.2, positivePrice, ite_eq_right hp.not_ge, ite_eq_right h.not_ge]
  have hd := positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 2.0472)
    (add_le_add_left h.le (Real.log L))
  have hmin := (min_le_right (positivePrice 2.0472 ξ) 0.32).trans premium_join.1
  linarith only [hd, he, premium_base hL hL' (le_refl (Real.log 2.0472)),
    mul_le_mul_of_nonneg_right hmin (sub_nonneg.mpr hL')]

private theorem premium_part {m y : ℝ} (hm : m ≤ 0.32) (hy : y ∈ Icc (0:ℝ) 1) (R : ℝ) :
    R-min R 0.32*(1-y) ≤ max R m-m*(1-y) := by
  rcases le_total R m with h|h
  · rw [min_eq_left (h.trans hm), max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right h hy.1]
  rw [max_eq_left h]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_min h hm) (sub_nonneg.mpr hy.2)) R

theorem boost_bound (hm : Modes md mg) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : g ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hL : 0 < L) (hl : L ≤ (1-b)*g+b*u) (ξ : ℝ) :
    sixP sixNegative (ξ+Real.log L) ≤
      boostPrice b md mg ξ-(1-b)*mg*(1-g)-b*md*(1-u) := by
  have hb' := sub_nonneg.mpr hb.2
  have hβ : (1-b)*g+b*u ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hg.2 hb', mul_le_mul_of_nonneg_left hu.2 hb.1]
  have hmf : md ≤ 0.32 ∧ mg ≤ 0.32 := by
    rcases hm with ⟨h,hg'⟩|⟨h,hg'⟩
    · exact ⟨h.trans_le hg'.2, hg'.2⟩
    exact ⟨h.trans_le (by norm_num), hg'.2.trans (by norm_num)⟩
  have hp := premium_loss (hL.trans_le hl) hβ ξ
  have hf := positivePrice_mono (by norm_num : (1:ℝ) ≤ 2.0472)
    (add_le_add_right (Real.log_le_log hL hl) ξ)
  unfold sixP boostPrice
  linarith only [sixNegative_nonneg (-(ξ+Real.log L)), hf, hp,
    mul_le_mul_of_nonneg_left (premium_part hmf.2 hg (positivePrice 2.0472 ξ)) hb',
    mul_le_mul_of_nonneg_left (premium_part hmf.1 hu (positivePrice 2.0472 ξ)) hb.1]

end JointEntropy.Hex
