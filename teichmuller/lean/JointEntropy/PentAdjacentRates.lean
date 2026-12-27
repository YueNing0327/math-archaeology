import JointEntropy.PentAdjacentCash
import JointEntropy.PentProjectionOpposite

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
theorem long_log (hr : r ∈ Icc (0.0292:ℝ) 0.7) : 0.05 ≤ r * (0.6*log (1/r)) := by
  have hr₀ : 0 < r := by linarith only [hr.1]
  rw [one_div,log_inv]
  have h (n : ℕ) := mul_le_mul_of_nonneg_left (tangents hr₀ n) hr₀.le
  rcases le_total r 0.06 with h₁|h₁
  · have hh := h 4; norm_num at hh
    nlinarith only [hh,hr.1,h₁]
  rcases le_total r 0.15 with h₂|h₂
  · have hh := h 3; norm_num at hh
    nlinarith only [hh,h₁,h₂]
  have hh := h 0; norm_num at hh
  nlinarith only [hh,h₂,hr.2]

theorem early_long (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hr : r ∈ Ioc (0:ℝ) L) (ht : 0.0292 ≤ r) :
    min b (L-r)*min (0.05/b) 0.59 ≤ r*(liquid p false L r + lift 1 r - lift 1 L) := by
  have hL₀ := zero_lt_one.trans_le hL
  have h₀ := hr.1
  have h₁ : min b (L-r)*min (0.05/b) 0.59 ≤ 0.05 := by
    have hh := mul_le_mul (min_le_left b (L-r)) (min_le_left (0.05/b) 0.59)
      (by positivity) hb
    refine hh.trans ?_
    rcases hb.eq_or_lt with h|h
    · rw [← h]; norm_num
    rw [mul_div_cancel₀ _ h.ne']
  rcases le_total r 0.7 with hs|hs
  · have he := margin_log hp hL₀ hr (by linarith)
    rw [min_eq_left hL] at he
    exact h₁.trans ((long_log ⟨ht,hs⟩).trans (mul_le_mul_of_nonneg_left he h₀.le))
  have h₂ : r/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos h₀ hL₀,(div_le_one hL₀).mpr hr.2⟩
  rw [liquid_eq hL₀ h₀]
  refine le_trans (b := r * cash p (r/L)) ?_ (mul_le_mul_of_nonneg_left
    (by linarith only [lift_anti h₀ hr.2]) h₀.le)
  rcases le_total (r/L) 0.85 with hu|hu
  · exact h₁.trans (by linarith only [mul_le_mul hs (mid_cash hp ⟨h₂.1,hu⟩) (by norm_num) h₀.le])
  have h₃ := mul_le_mul_of_nonneg_left (high_cash hp ⟨hu,h₂.2⟩) h₀.le
  rw [show r*(0.59*(1-r/L)/(r/L)) = (L-r)*0.59 by field_simp] at h₃
  exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) (by positivity) (sub_nonneg.mpr hr.2)).trans h₃

theorem adjacent_rates (hp : p ∈ Ioc (1:ℝ) 9.411) (L b : ℝ) (hL : 0 < L) (hb : b ∈ Icc (0:ℝ) L) :
    0 ≤ earlyRate false L b ∧ 0 ≤ lateRate false L b ∧
    (∀ r ∈ Ioc (0:ℝ) L, 0 ≤ liquid p false L r) ∧
    (∀ r ∈ Ioc (0:ℝ) L, splitAt false L ≤ r → min b (L-r)*earlyRate false L b ≤
      r*(liquid p false L r + (lift 1 r - lift 1 L))) ∧
    (∀ r ∈ Ioc (0:ℝ) L, r ≤ b+splitAt false L → lateRate false L b ≤ liquid p false L r + lift 1 r - lift 1 L) := by
  let T := splitAt false L
  have hT : 0 < T := by unfold T splitAt tau; split_ifs <;> positivity
  have hTL : T ≤ L := by unfold T splitAt tau; split_ifs <;> simp_all <;> linarith
  have ht : 0 < b+T := add_pos_of_nonneg_of_pos hb.1 hT
  have hlog {s t : ℝ} (hs : 0 < s) (h : s ≤ t) := log_nonneg ((one_le_div hs).mpr h)
  refine ⟨?_,?_,liquid_false hp hL,?_,?_⟩
  · simp only [earlyRate,Bool.false_eq_true,false_or]
    split
    · exact le_min (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT.le) (hlog hT hTL)) hb.1)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hL).mpr hb.2)))
    exact le_min (div_nonneg (by norm_num) hb.1) (by norm_num)
  · simp only [lateRate,Bool.false_eq_true,false_or]
    split
    · have hu := lt_min hL ht
      exact mul_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (lift_anti hu (min_le_left _ _)))
        (hlog hu (min_le_left _ _)))
    exact mul_nonneg (by norm_num) (hlog (lt_min (by norm_num) ht) (min_le_left _ _))
  · intro r hr htr
    rw [← add_sub_assoc]
    simp only [earlyRate,Bool.false_eq_true,false_or]
    split
    · rename_i h
      have hh := margin_log hp hL hr (hr.2.trans h.le)
      rw [min_eq_right h.le] at hh
      exact (early_entropy hL hb hT hr htr).trans (mul_le_mul_of_nonneg_left hh hr.1.le)
    rename_i h
    have h₁ := le_of_not_gt h
    simp [splitAt,show ¬ L ≤ 0.73 by linarith] at htr
    exact early_long hp h₁ hb.1 hr htr
  intro r hr htr
  simp only [lateRate,Bool.false_eq_true,false_or]
  split
  · rename_i h
    have hu := lt_min hL ht
    have hru := le_min hr.2 htr
    have hm := log_le_log (div_pos hL hu) (div_le_div_of_nonneg_left hL.le hr.1 hru)
    unfold T at hm
    linarith only [margin_short hp hL h hr,hm,lift_anti hr.1 hru]
  rename_i h
  rcases le_total r 0.73 with hr₁|hr₁
  · have hu := lt_min (show (0:ℝ) < 0.73 by norm_num) ht
    have hm := log_le_log (div_pos (by norm_num : (0:ℝ) < 0.73) hu)
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.73) hr.1 (le_min hr₁ htr)).trans
        (div_le_div_of_nonneg_right (le_min (by norm_num : (0.73:ℝ) ≤ 1) (le_of_not_ge h)) hr.1.le))
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.6)).trans (margin_log hp hL hr (by linarith))
  rw [min_eq_left (hr₁.trans htr),div_self (by norm_num : (0.73:ℝ) ≠ 0),log_one,mul_zero]
  linarith only [liquid_false hp hL r hr,lift_anti hr.1 hr.2]

end JointEntropy.Grid.PentProjection
