import JointEntropy.PentCreditAxes
import JointEntropy.PentNormalLower
import JointEntropy.PentRange

noncomputable section
namespace JointEntropy.PentCredit
open Set JointEntropy.Grid MeasureTheory
set_option maxHeartbeats 800000
variable {p h w x z m l a : ℝ}

variable {c : Pt 4} {i k : Fin 4}

theorem scale_share (r : Range p) (hh : 0 < h) (hx : 0 < x) (hz : 0 ≤ z)
    (hl : 0 ≤ l) (hlh : l ≤ h) {s : ℝ} (hs : (x^p+z^p)/h^p ≤ s) :
    (x^p/h^p)/s * (1-disc p s) ≤ pm p l x z := by
  have hx₀ := Real.rpow_pos_of_pos hx p
  have hh₀ := Real.rpow_pos_of_pos hh p
  have hs₀ : 0 < x^p + z^p := by positivity
  have he (b : ℝ) : drop p 1 b = disc p b := by simp [drop]
  have hd := demand_dec r zero_le_one (div_pos hs₀ hh₀) hs
  rw [he,he] at hd
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hd (div_nonneg hx₀.le hh₀.le)).trans ?_
  rw [← mul_div_assoc,mul_comm _ (1-_),mul_div_assoc,div_div_div_cancel_right₀ hh₀.ne',
    mul_comm,pm,ordinary]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  have ht := drop_mono r hl hlh hs₀.le
  conv_rhs at ht => rw [drop,ite_eq_right hh.ne']
  exact ht

theorem real_share (r : Range p) (hc : 0 ≤ c) (hne : i ≠ k)
    (hh : 0 < h) (hw : 0 < w) (hi : c i = (1/h)^p) (hk : c k = (w/h)^p)
    (hl : 0 ≤ l) (hlh : l ≤ h) (ha : 0 ≤ a) (haw : a ≤ w) :
    gamma p * qHat p c i ≤ P l a := by
  rw [qHat,mul_div_cancel₀ _ (gamma_pos r.one).ne']
  refine (project_axes hne (share_integrable r.one hc i) (pm_scaled r hl ha) ?_).trans (P_bound r hl ha)
  intro y hy
  have hx : 0 < y i := (hy i (mem_univ _)).1
  have hz : 0 < y k := (hy k (mem_univ _)).1
  obtain ⟨he,hb⟩ := two_terms r hc hne hy hh hw hi hk
  rw [share,loss,he]
  exact scale_share r hh hx (mul_nonneg ha hz.le) hl hlh ((div_le_div_of_nonneg_right
    (add_le_add le_rfl (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right haw hz.le)
      (zero_lt_one.trans r.one).le)) (by positivity)).trans hb)

theorem actual_rows (r : Range p) : RealRows p := by
  intro c i k hne hc h w u hh hw hi hk hq hj hu huq
  refine ⟨hh,hw,mul_pos hh hq,mul_pos (div_pos hh hw) hj,hu,
    ⟨by linarith only [r.g.1],r.g.2⟩,fun hs => small_angle r hc i hh hs hi hq huq,?_,?_⟩
  · intro l a hl hlh ha haw
    refine ⟨real_q r hc hne hh hw hi hk hl hlh ha haw,?_⟩
    have hg := gamma_pos r.one
    have h₁ := (mul_le_mul_of_nonneg_left huq hg.le).trans (real_share r hc hne hh hw hi hk hl hlh ha haw)
    rw [div_mul_eq_mul_div,le_div_iff₀ hg]
    linarith only [mul_le_mul_of_nonneg_left h₁ hh.le]
  intro l b hl hlh hwb
  have hb := hw.trans_le hwb
  have he : 1/(h/w) = w/h := by field_simp
  have he₁ : (1/w)/(h/w) = 1/h := by field_simp
  exact real_q r hc hne.symm (div_pos hh hw) (one_div_pos.mpr hw) (by rwa [he]) (by rwa [he₁])
    (div_nonneg hl hb.le) ((div_le_div_of_nonneg_right hlh hb.le).trans
      (div_le_div_of_nonneg_left hh.le hw hwb)) (one_div_pos.mpr hb).le (one_div_le_one_div_of_le hw hwb)

theorem actual_five : RealRows (Teichmuller.R 5) :=
  actual_rows ⟨Teichmuller.five_lower,Teichmuller.five_upper.le⟩

end JointEntropy.PentCredit
