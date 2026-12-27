import JointEntropy.PentTailZero

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {v e y d : ℝ}

def credit (L : ℝ) := 0.6*(tau L*L)*log (L/(tau L*L))
def ZeroEarly (p : ℝ) : Prop := ∀ L t v : ℝ, L ∈ Ioc (0:ℝ) 0.4 → t ∈ Ioc (0:ℝ) 1 →
  v ∈ Icc (0:ℝ) t → remainder p t v (2*√(1/L)) 0 ≤ L + 2*(1-t)*√(credit L)

theorem high_credit (o : Bool) (hl : 0.4 < L) :
    0.048 ≤ 0.6*splitAt o L*log (L/splitAt o L) := by
  have hL : 0 < L := by linarith
  unfold splitAt
  split
  · have ht : tau L = 0.08 := by unfold tau;split_ifs <;>linarith
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12.5^2/2^7)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
    have hx : 2.5 ≤ log 12.5 := by
      rw [show ((12.5:ℝ)^2/2^7)⁻¹ = 0.8192 by norm_num] at h
      push_cast at h;linarith only [h,Real.log_two_gt_d9]
    rw [ht,show L/(0.08*L) = 12.5 by field_simp;ring]
    linarith only [mul_le_mul hl.le hx (by norm_num) hL.le]
  rename_i h
  have hh : 0.73 ≤ L := le_of_not_ge (fun hh => h (.inr hh))
  have hm := log_le_log (by norm_num : (0:ℝ) < 2^4) (show 2^4 ≤ L/0.0292 by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.0292)];linarith)
  rw [log_pow] at hm;push_cast at hm
  linarith only [hm,Real.log_two_gt_d9]

theorem early_amgm (hb : 0 < b) (hd : 0 ≤ d) (hy : y ≤ 0.325) (hy₁ : y ≤ 0.59*d) :
    y ≤ b + d*(0.048/b) := by
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hb]
  by_cases h : 0 ≤ y
  · linarith only [mul_le_mul hy hy₁ h (by norm_num),sq_nonneg (y-2*b),hd]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb.le,hd,sq_nonneg b]

theorem early_small (hz : ZeroEarly p) (hl : L ∈ Ioc (0:ℝ) 0.4) (hb : 0 < b)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e) :
    deficit p t e v-Qbase L (t+e) ≤ b+(1-t)*(credit L/b) := by
  have hL := hl.1
  have hs := add_pos_of_pos_of_nonneg ht.1 he
  have hD : 3 ≤ 2*√(1/L) := by
    have h₁ : 1.5 ≤ √(1/L) := Real.le_sqrt_of_sq_le ((le_div_iff₀ hL).mpr (by linarith only [hl.2]))
    linarith
  have hh : remainder p t v (2*√(1/L)) e ≤ remainder p t v (2*√(1/L)) 0 := by
    rcases he.eq_or_lt with eq|he₀
    · rw [eq]
    have hcont : ContinuousOn (remainder p t v (2*√(1/L))) (Icc 0 e) :=
      fun _ hy => (tail_deriv ht.1 hy.1).continuousAt.continuousWithinAt
    obtain ⟨z,hz₁,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he) hcont
    rcases hz₁.1.eq_or_lt with h|h
    · rw [h];exact hm (right_mem_Icc.mpr he)
    have h₁ := left_max (tail_deriv (v := v) (p := p) (D := 2*√(1/L)) ht.1 hz₁.1) h
      (fun y hy => hm ⟨hy.1,hy.2.trans hz₁.2⟩)
    linarith only [h₁,slope_lt ht.1 hv h (2*√(1/L)),hD,lt_min (add_pos_of_nonneg_of_pos hv.1 h) zero_lt_one]
  rw [margin_eq hL hs he,root_id ⟨hL,by linarith only [hl.2]⟩]
  have hc : 0 ≤ credit L := by
    have hu := mul_pos (tau_mem L).1 hL
    exact mul_nonneg (by positivity) (log_nonneg ((one_le_div hu).mpr
      (mul_le_of_le_one_left hL.le (by linarith only [(tau_mem L).2]))))
  have h₂ : 2*(1-t)*√(credit L) ≤ b+(1-t)*(credit L/b) := by
    rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hb]
    have h₃ := sq_nonneg (b-(1-t)*√(credit L))
    rw [sub_sq,mul_pow,sq_sqrt hc] at h₃
    linarith only [h₃,mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) hc]
  linarith only [h₂,hh,hz L t v hl ht hv]

end JointEntropy.Grid.PentProjection
