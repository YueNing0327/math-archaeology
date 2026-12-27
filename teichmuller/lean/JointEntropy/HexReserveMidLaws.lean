import JointEntropy.HexReserveDefs
import JointEntropy.HexSlope

/-! Both sides of the middle reserve check decrease with the width.
Thus the upper side can be taken at the left endpoint and the lower side
at the right endpoint, even across a join of the negative price. -/

noncomputable section
open Set
namespace JointEntropy.Hex.ReserveMid

def shift (b : ℝ) := min (Real.log 2) ((1/6)*(1-b)/b)

def point (b : ℝ) := -Real.log b + shift b

def upper (b : ℝ) :=
  let m := sixNegativeSlope (point b)
  let w := max (m-b) 0
  (1+shift b)*m + w*w/2

def lower (b : ℝ) := b-1-Real.log b + sixNegative (point b)

private theorem shift_nonneg {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) : 0 ≤ shift b :=
  le_min (Real.log_nonneg (by norm_num)) (div_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hb.2)) hb.1.le)

theorem point_nonneg {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) : 0 ≤ point b :=
  add_nonneg (neg_nonneg.mpr (Real.log_nonpos hb.1.le hb.2)) (shift_nonneg hb)

private theorem shift_anti : AntitoneOn shift (Ioc (0:ℝ) 1) := by
  intro a ha b hb hab
  exact min_le_min le_rfl ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hab 1) (by norm_num : (0:ℝ) ≤ 1/6))
    hb.1.le).trans (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ha.2)) ha.1 hab))

private theorem point_anti : AntitoneOn point (Ioc (0:ℝ) 1) := by
  intro a ha b hb hab
  exact add_le_add (neg_le_neg (Real.log_le_log ha.1 hab)) (shift_anti ha hb hab)

theorem upper_anti : AntitoneOn upper (Ioc (0:ℝ) 1) := by
  intro a ha b hb hab
  have hm := slope_mono (point_anti ha hb hab)
  have hw := max_le_max (sub_le_sub hm hab) (le_refl (0:ℝ))
  refine add_le_add (mul_le_mul (add_le_add_right (shift_anti ha hb hab) 1) hm
    (sixNegativeSlope_mem _).1 (add_nonneg zero_le_one (shift_nonneg ha))) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul hw hw (le_max_right _ _) (le_max_right _ _)) (by norm_num)

theorem lower_anti : AntitoneOn lower (Ioc (0:ℝ) 1) := by
  intro a ha b hb hab
  refine add_le_add ?_ (sixNegative_mono (point_anti ha hb hab))
  have h := Real.log_le_sub_one_of_pos (div_pos ha.1 hb.1)
  rw [Real.log_div ha.1.ne' hb.1.ne'] at h
  have h' : a/b - 1 ≤ a-b := by
    rw [sub_le_iff_le_add, div_le_iff₀ hb.1]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (sub_nonneg.mpr hb.2)]
  linarith only [h, h']

end JointEntropy.Hex.ReserveMid
