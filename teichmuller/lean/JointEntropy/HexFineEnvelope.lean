import JointEntropy.HexSmallDefs
import JointEntropy.HexHighSlope

/-! Old-slope compensation, six-small-slope.md (2). At low initial slopes
the factor 1+y pays the difference of slope bounds. -/
open Real Set
namespace JointEntropy.Hex
variable {u y a b : ℝ}

theorem fine_shift_bounds (hu : u ∈ Icc 0 (log 2)) (hy : 0 ≤ y) :
    shift y u ∈ Icc (0:ℝ) (1.851*y) := by
  have hδ : 0 ≤ 0.157+u := by linarith only [hu.1]
  have hs : 1+0.157+u ≤ 1.851 := by linarith only [hu.2, log_two_lt_d9]
  unfold shift
  refine ⟨?_, ?_⟩
  · linarith only [hy, mul_le_of_le_one_left hδ (exp_le_one_iff.mpr (neg_nonpos.mpr hy))]
  · linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) hδ,
      mul_le_mul_of_nonneg_right hs hy]

private theorem slope_bound (hy : 0 ≤ y) (hΔ : b-a ∈ Icc (0:ℝ) (1.851*y)) :
    max 0 (max (1.0472-0.52*(b-a)) (1.0472-0.067-0.38*(b-a))) ≤
      min (offset a) (offset b) + (1+y)*(1.0472-offset a) := by
  have hm := sub_nonneg.mpr (price_extra a).2
  have hn := le_min (price_extra a).1 (price_extra b).1
  have hs : offset a - min (offset a) (offset b) ≤ 0.52*(b-a) := by
    have h := offset_drop (w := a) hΔ.1
    rw [add_sub_cancel] at h
    rw [sub_le_comm]
    exact le_min (sub_le_self _ (mul_nonneg (by norm_num) hΔ.1)) (sub_le_comm.mp h)
  refine max_le (add_nonneg hn (mul_nonneg (by positivity) hm)) (max_le ?_ ?_)
  · linarith only [hs, mul_nonneg hy hm]
  · rcases le_or_gt (offset a) 0.535 with h | h
    · linarith only [hs, hΔ.2, hy, mul_le_mul_of_nonneg_left h hy]
    have hd := high_slope hΔ.1 h
    rw [add_sub_cancel] at hd
    have he : offset a - min (offset a) (offset b) ≤ 0.38*(b-a)+0.067 := by
      rw [sub_le_comm]
      exact le_min (sub_le_self _ (by linarith only [hΔ.1])) (sub_le_comm.mp hd)
    linarith only [he, mul_nonneg hy hm]

/-- The clipped second slope satisfies the envelope at the matching
length ratio, since (1+y) exp(-y) ≤ 1. -/
theorem old_slope_at_match (hu : u ∈ Icc 0 (log 2)) (hy : 0 ≤ y)
    (hΔ : b-a = shift y u) :
    (1+0.157+u)*offset a - exp (-y)*(1+0.157+u+y-(b-a))*min (offset a) (offset b) - y ≤
      sixD u y (shift y u) := by
  let V := 1+exp (-y)*(0.157+u)
  have hV : 0 ≤ V := by have := hu.1; unfold V; positivity
  have hS : V ≤ 1+0.157+u := by
    unfold V
    linarith only [mul_le_of_le_one_left (by linarith only [hu.1] : 0 ≤ 0.157+u)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hy))]
  have hr : exp (-y)*(1+y) ≤ 1 := by
    rw [add_comm]
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos (-y)).le).trans_eq ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hfac : exp (-y)*V*(1+y) ≤ 1+0.157+u := by
    rw [mul_right_comm]
    exact (mul_le_of_le_one_left hV hr).trans hS
  have he : 1+0.157+u+y-(b-a) = V := by rw [hΔ, shift]; unfold V; ring
  have hd : b-a ∈ Icc (0:ℝ) (1.851*y) := by rw [hΔ]; exact fine_shift_bounds hu hy
  have h := mul_le_mul_of_nonneg_left (slope_bound hy hd) (mul_nonneg (exp_pos (-y)).le hV)
  rw [he, sixD, ← hΔ]
  change _ ≤ (1+0.157+u)*1.0472 - y - exp (-y)*V*_
  linarith only [h, mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr (price_extra a).2)]

end JointEntropy.Hex
