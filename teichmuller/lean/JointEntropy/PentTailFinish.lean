import JointEntropy.PentTailEarly

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {v e : ℝ}

theorem pay_early (hp : p ∈ Ioc (1:ℝ) 9.411) (hz : ZeroEarly p) (hw : ZeroLate p) (o : Bool)
    (hL : 0 < L) (hb : b ∈ Ioc (0:ℝ) L) (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t)
    (he : 0 ≤ e) : deficit p t e v-Qbase L (t+e) ≤ b+(1-t)*earlyRate o L b := by
  have hd := sub_nonneg.mpr ht.2
  have hs := add_pos_of_pos_of_nonneg ht.1 he
  have hy := sub_le_self (deficit p t e v) (Qbase_nn hL hs)
  have ha := deficit_le hp (Ioc_subset_Icc_self ht) hv he hs
  have h₁ := early_amgm hb.1 hd (hy.trans ha.2.2) (hy.trans ha.2.1)
  unfold earlyRate
  split
  · rw [mul_min_of_nonneg _ _ hd,add_min]
    refine le_min ?_ ?_
    · rcases le_or_gt L 0.4 with h|h
      · simp only [splitAt,ite_eq_left (show o ∨ L ≤ 0.73 from .inr (by linarith))]
        exact early_small hz ⟨hL,h⟩ hb.1 ht hv he
      exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (high_credit o h) hb.1.le) hd))
    rcases le_total (0.6*(1-t)) L with h|h
    · have hh := mul_le_mul_of_nonneg_right h (div_nonneg hb.1.le hL.le)
      rw [mul_div_cancel₀ _ hL.ne'] at hh
      linarith only [hh,hd,hy,ha.2.1]
    · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ((div_le_one hL).mpr hb.2))
      rw [mul_sub L,mul_div_cancel₀ _ hL.ne'] at hh
      have hl : L ≤ 1 := by linarith only [ht.1,h]
      have h₀ := small_late hw true ⟨hL,hl⟩ (right_mem_Icc.mpr hL.le) ht hv he
      have h₃ : lateRate true L L = 0 := by
        have heq : min L (L+tau L*L) = L := min_eq_left (le_add_of_nonneg_right (mul_pos (tau_mem L).1 hL).le)
        simp [lateRate,splitAt,heq,hL.ne']
      rw [h₃] at h₀
      linarith only [hh,h₀]
  rw [mul_min_of_nonneg _ _ hd,add_min]
  exact le_min (h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by norm_num) hb.1.le) hd))) (by linarith only [hy,ha.2.1,hb.1])


theorem short_of_zero (hp : p ∈ Ioc (1:ℝ) 9.411) (hz : ZeroEarly p) (hw : ZeroLate p) : ShortRows p := by
  intro o L b t v e hL hb ht hv he hs _
  have hc : 0 ≤ earlyRate o L b ∧ 0 ≤ lateRate o L b := by
    cases o
    · exact ⟨(adjacent_rates hp L b hL (Ioc_subset_Icc_self hb)).1,
        (adjacent_rates hp L b hL (Ioc_subset_Icc_self hb)).2.1⟩
    exact ⟨(opposite_rates hp L b hL (Ioc_subset_Icc_self hb)).1,
      (opposite_rates hp L b hL (Ioc_subset_Icc_self hb)).2.1⟩
  rcases ht.1.eq_or_lt with h|h
  · have h₂ := (angle_bounds hp (show v ∈ Icc (0:ℝ) 1 from ⟨hv.1,hv.2.trans ht.2⟩)).1
    have h₃ : 0 ≤ log ((1+e)/(t+e)) := log_nonneg ((one_le_div hs).mpr (add_le_add ht.2 le_rfl))
    have h₄ := le_min (mul_nonneg (sub_nonneg.mpr ht.2) hc.1) (mul_nonneg (add_nonneg hv.1 he) hc.2)
    unfold deficit
    rw [show 1-t = 1 by linarith,one_mul] at h₄ ⊢
    rw [one_mul]
    linarith only [h,h₂,hv.2,hb.1,h₄,Qbase_nn hL hs,mul_nonneg (add_nonneg hv.1 he) h₃]
  have h₁ := pay_early hp hz hw o hL hb ⟨h,ht.2⟩ hv he
  have h₂ : deficit p t e v-Qbase L (t+e) ≤ b+(v+e)*lateRate o L b := by
    rcases le_total L 1 with hl|hl
    · exact small_late hw o ⟨hL,hl⟩ (Ioc_subset_Icc_self hb) ⟨h,ht.2⟩ hv he
    exact big_late hw o hl hb.1.le ⟨h,ht.2⟩ hv he
  rw [add_min];exact le_min (by linarith) (by linarith)

end JointEntropy.Grid.PentProjection

namespace Teichmuller
open JointEntropy Grid PentProjection
theorem all_of_zero_tail (hz : ZeroEarly (R 5)) (hw : ZeroLate (R 5)) : AllDimensions :=
  all_of_short_rows (short_of_zero ⟨by linarith only [five_lower],five_upper.le⟩ hz hw)
end Teichmuller
