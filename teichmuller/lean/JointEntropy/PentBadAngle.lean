import JointEntropy.PentBadScalar
import JointEntropy.PentNormalRateCash

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {v e s d : ℝ}

theorem omega_up (hp : p ∈ Ioc (1:ℝ) 9.411) (hv : v ∈ Icc (0:ℝ) 1) :
    1.001*ω p v ≤ omegaUp v := by
  have hu := zero_lt_one.trans hp.1
  have h₀ := sub_nonneg.mpr hv.2
  have hh := rpow_one_add_le_one_add_mul_self (by linarith only [hv.2] : -1 ≤ -v)
    (by norm_num : (0:ℝ) ≤ 0.589) (by norm_num : (0.589:ℝ) ≤ 1)
  rw [← sub_eq_add_neg] at hh
  have he := Real.rpow_le_rpow_of_exponent_ge' h₀ (sub_le_self _ hv.1) hu.le hp.2
  have hpow : (1-v)^10/(1-0.589*v) ≤ (1-v)^p := by
    refine le_trans ?_ he
    rw [div_le_iff₀ (by linarith only [hv.2] : 0 < 1-0.589*v)]
    have h := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg h₀ 9.411)
    rw [← Real.rpow_add' h₀ (by norm_num),show (9.411:ℝ)+0.589 = (10:ℕ) by norm_num,Real.rpow_natCast] at h
    linarith only [h]
  rw [ω,omegaUp,← mul_assoc]
  exact mul_le_mul (by linarith only [one_div_le_one_div_of_le hu hp.2])
    (sub_le_sub_left hpow _) (sub_nonneg.mpr (rpow_le_one h₀ (sub_le_self _ hv.1) hu.le)) (by norm_num)

theorem log_charge (hh : 0 < h) (hv : 0 < v) (ht : 0 < t) {n : ℝ} (hn : 0 < n) :
    (1-t)*h+v*log t ≤ h-(2+log n-n*v/h)*v := by
  have h₁ := log_le_sub_one_of_pos (show 0 < t*h/v by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < n*v/h by positivity)
  rw [log_div (by positivity) hv.ne',log_mul ht.ne' hh.ne'] at h₁
  rw [log_div (by positivity) hh.ne',log_mul hn.ne' hv.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hv.le
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ hv.ne'] at h₃
  linarith only [h₃]

theorem angle_bounds (hp : p ∈ Ioc (1:ℝ) 9.411) (hv : v ∈ Icc (0:ℝ) 1) :
    1.001*ω p v ≤ 9*v ∧ 1.001*ω p v-v ≤ 0.59 ∧
    ∀ t ∈ Ioc (0:ℝ) 1, (1-t)*(1.001*ω p v)+v*log t ≤ 0.325 := by
  have h₀ : 1.001*ω p v ≤ 9*v := by
    rcases hv.1.eq_or_lt with h|h
    · subst v; simp [ω]
    linarith only [(basic_rate hp ⟨h,hv.2⟩).2,h]
  refine ⟨h₀,?_⟩
  rcases le_total v 0.03 with h|h
  · refine ⟨by linarith,fun t ht => ?_⟩
    have hm := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2)
    linarith only [hm,h,mul_nonneg ht.1.le hv.1,mul_nonpos_of_nonneg_of_nonpos hv.1 (log_nonpos ht.1.le ht.2)]
  have hu := omega_up hp hv
  obtain ⟨ha,hb⟩ := cap_box ⟨h,hv.2⟩
  refine ⟨by linarith,fun t ht => ?_⟩
  have hv₀ : 0 < v := by linarith
  by_cases hpos : 0 < omegaUp v
  case neg => linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hu.trans (le_of_not_gt hpos)),
    mul_nonpos_of_nonneg_of_nonpos hv.1 (log_nonpos ht.1.le ht.2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2)) le_rfl).trans ?_
  rcases hb with a|a
  · have h₄ := log_charge hpos hv₀ ht.1 (by norm_num : (0:ℝ) < 4)
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at h₄
    norm_num at h₄
    linarith only [h₄,a,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hv.1,hv₀]
  have h₁ := log_charge hpos hv₀ ht.1 zero_lt_one
  rw [log_one,one_mul] at h₁
  linarith only [h₁,a]

end JointEntropy.Grid.PentProjection
