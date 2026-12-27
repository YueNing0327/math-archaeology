import JointEntropy.PentBadDeficit
import JointEntropy.PentRemaining

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {s v e : ℝ}

theorem long_curve {u : ℝ} (hu : 1.414 ≤ u) :
    min (0.1625*u^2) 9 ≤ 0.193 + 2*ξ u := by
  have h₀ : 0 < u := by linarith
  have cut {a : ℝ} (ha : 0 < a) : log u ≤ log a + u/a - 1 := by
    have h := log_le_sub_one_of_pos (div_pos h₀ ha)
    rw [log_div h₀.ne' ha.ne'] at h; linarith
  unfold ξ
  rcases le_total u 1.7 with h|h
  · have he := cut (by norm_num : (0:ℝ) < 1.414)
    have h₁ := log_le_log (by norm_num : (0:ℝ) < 1.414^2) (by norm_num : (1.414:ℝ)^2 ≤ 2)
    rw [log_pow] at h₁
    push_cast at h₁
    rw [show u/1.414 = (500/707)*u by ring] at he
    exact (min_le_left _ _).trans (by linarith only [he,h₁,Real.log_two_lt_d9,hu,h,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)])
  rcases le_total u 2.5 with h₁|h₁
  · exact (min_le_left _ _).trans (by nlinarith only [cut (by norm_num : (0:ℝ) < 2),Real.log_two_lt_d9,h,h₁])
  rcases le_total u 5 with h₂|h₂
  · have he := cut (by norm_num : (0:ℝ) < 2^2)
    rw [log_pow] at he; push_cast at he
    exact (min_le_left _ _).trans (by nlinarith only [he,Real.log_two_lt_d9,h₁,h₂])
  have he := cut (by norm_num : (0:ℝ) < 2^3)
  rw [log_pow] at he; push_cast at he
  rcases le_total u 7.5 with h₃|h₃
  · exact (min_le_left _ _).trans (by nlinarith only [he,Real.log_two_lt_d9,h₂,h₃])
  exact (min_le_right _ _).trans (by linarith only [he,Real.log_two_lt_d9,h₃])

theorem long_floor (opp : Bool) (hL : 0 < L) (hs : 0 < s) (hh : 0 ≤ h) (hl : 2*L ≤ s) :
    b+s*(0.193+lift 1 (s/2)) ≤ base opp L b s h := by
  have h₁ : lift 1 (s/2) ≤ lift 1 L := lift_anti hL (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
  have h₃ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hs.le
  cases opp
  · rw [base,good_raw hL hs hh]
    let Z := max L h
    have hz := hL.trans_le (le_max_left L h)
    have hZ : h ≤ Z := le_max_right _ _
    have hcost : outside false true L s h ≤ 1.8*h + 0.0252*s := by
      simp only [outside,Bool.false_eq_true,ite_false,ite_true]
      have ha := mul_le_mul_of_nonneg_left (min_le_right (1.33+1.28*(s/Z)) (4+0.07*(s/Z))) hh
      have hb := mul_le_mul_of_nonneg_right hZ (div_nonneg hs.le hz.le)
      rw [mul_div_cancel₀ _ hz.ne'] at hb
      unfold Z at ha
      linarith only [ha,hb]
    have hlog := log_le_sub_one_of_pos (show 0 < 2*L/s by positivity)
    rw [log_div (by positivity) hs.ne',log_mul (by norm_num) hL.ne'] at hlog
    have h₄ := mul_le_mul_of_nonneg_right hlog hs.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ hs.ne'] at h₄
    rw [Qbase,log_div hs.ne' hL.ne']
    rcases le_total s (3*L) with hu|hu
    · have hv : s/Z ≤ 3 := (div_le_iff₀ hz).mpr (by linarith [le_max_left L h])
      have he := mul_le_mul_of_nonneg_left (min_le_right (1.33+1.28*(s/Z)) (4+0.07*(s/Z))) hh
      simp only [outside,Bool.false_eq_true,ite_false,ite_true]
      change _ ≤ _ - 0.36*h*(1+min (1.33+1.28*(s/Z)) (4+0.07*(s/Z)))
      linarith only [he,h₂,h₃,h₄,hs,hl,hh,mul_le_mul_of_nonneg_left hv hh]
    linarith only [hcost,h₂,h₃,h₄,hs,hu,hh]
  · rw [opposite_raw hL hs hh,Qbase,log_div hs.ne' hL.ne',log_div (by positivity) hL.ne']
    have hlog := log_le_sub_one_of_pos (show 0 < 2*(L+h)/s by positivity)
    rw [log_div (by positivity) hs.ne',log_mul (by norm_num) (by positivity)] at hlog
    have h₄ := mul_le_mul_of_nonneg_right hlog hs.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ hs.ne'] at h₄
    linarith only [h₂,h₃,h₄,hl,hs]

theorem long_deficit (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e) (hs : 0 < t+e) :
    deficit p t e v ≤ (t+e)*(0.193+lift 1 ((t+e)/2)) := by
  rcases le_total 1 (t+e) with h|h
  · linarith only [deficit_large hp ht hv h,h,mul_nonneg hs.le (lift_nn ((t+e)/2))]
  let u := √(1/((t+e)/2))
  have hu : 1.414 ≤ u := by
    apply Real.le_sqrt_of_sq_le; rw [le_div_iff₀ (by positivity)]; linarith
  rw [lift,max_eq_right (show 1 ≤ u by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (long_curve hu) hs.le)
  obtain ⟨h₁,_,h₂⟩ := deficit_le hp ht hv he hs
  rw [mul_min_of_nonneg _ _ hs.le]
  refine le_min (h₂.trans_eq ?_) (by linarith)
  unfold u; rw [sq_sqrt (by positivity)];field_simp;ring

end JointEntropy.Grid.PentProjection
