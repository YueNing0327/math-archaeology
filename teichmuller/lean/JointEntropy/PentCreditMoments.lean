import JointEntropy.PentCreditMomentTotal
import JointEntropy.PentCreditReflect

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {g k : ℝ}
theorem mass_total (r : Range p) : total p (gamma p) (p-3) ∈ Icc (1.041:ℝ) 1.061 := by
  have he : total p (gamma p) (p-3) = piece p .mass 0 1000000000000 := by
    rw [total,tail,← intervalIntegral.integral_add ((kernel_cont r _).intervalIntegrable _ _)
      ((tail_cont r _ (by linarith only [r.lo] : 0 ≤ p-3)).intervalIntegrable _ _),piece,
      show val 0=0 by norm_num [val],show val 1000000000000=1 by norm_num [val,D]]
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    simp only [kernel,integrand,abs_of_nonneg hx.1,Real.rpow_neg (show 0 ≤ 1+x^p from add_nonneg zero_le_one (Real.rpow_nonneg hx.1 _)),div_eq_mul_inv]
    ring
  rw [he]
  have hs := massCheck.2 r
  exact ⟨le_trans (by norm_num [val,D]) hs.1,hs.2.trans (by norm_num [val,D])⟩
theorem share_total (r : Range p) : total p 1 (p-2) ∈ Icc (1.018:ℝ) 1.028 := by
  have he : total p 1 (p-2) = piece p .share 0 1000000000000 := by
    rw [total,tail,← intervalIntegral.integral_add ((kernel_cont r _).intervalIntegrable _ _)
      ((tail_cont r _ (by linarith only [r.lo] : 0 ≤ p-2)).intervalIntegrable _ _),piece,
      show val 0=0 by norm_num [val],show val 1000000000000=1 by norm_num [val,D]]
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    simp only [kernel,integrand,abs_of_nonneg hx.1,Real.rpow_neg_one,div_eq_mul_inv]
    ring
  rw [he]
  have hs := shareCheck.2 r
  exact ⟨le_trans (by norm_num [val,D]) hs.1,hs.2.trans (by norm_num [val,D])⟩
theorem kernel_bounds (hg : g ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    kernel p g t ∈ Icc (1-g*t^p) 1 := by
  rw [kernel,abs_of_nonneg ht]
  have hn := Real.rpow_nonneg ht p
  have hz : 0 < 1+t^p := by positivity
  refine ⟨?_,Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hn) (neg_nonpos.mpr hg.1)⟩
  rw [Real.rpow_neg hz.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hz _)]
  rcases le_total 0 (1-g*t^p) with he|he
  · exact (mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t^p) hg.1 hg.2) he).trans
      (by nlinarith only [sq_nonneg (g*t^p)])
  · exact (mul_nonpos_of_nonpos_of_nonneg he (Real.rpow_nonneg hz.le _)).trans zero_le_one
theorem power_int (hk : 0 ≤ k) (t : ℝ) : (∫ x in (0:ℝ)..t, x^k) = t^(k+1)/(k+1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < k)),Real.zero_rpow (by linarith : k+1 ≠ 0),sub_zero]
theorem pow_cont (hk : 0 ≤ k) : Continuous (fun x : ℝ => x^k) :=
  continuous_id'.rpow_const fun _ => Or.inr hk
theorem tail_bounds (r : Range p) (hg : g ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    tail p g k t ∈ Icc (t^(k+1)/(k+1) - g*(t^(k+p+1)/(k+p+1))) (t^(k+1)/(k+1)) := by
  have hp := zero_lt_one.trans r.one
  have hi := (tail_cont r g hk).intervalIntegrable 0 t (μ := volume)
  have hk1 := (pow_cont hk).intervalIntegrable 0 t (μ := volume)
  have hk2 := (pow_cont (add_nonneg hk hp.le)).intervalIntegrable 0 t (μ := volume)
  rw [tail,← power_int hk,← power_int (add_nonneg hk hp.le),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hk1 (hk2.const_mul g)]
  constructor
  · apply intervalIntegral.integral_mono_on ht (hk1.sub (hk2.const_mul g)) hi
    intro x hx
    simp only [Real.rpow_add_of_nonneg hx.1 hk hp.le]
    linarith only [mul_le_mul_of_nonneg_left (kernel_bounds (p := p) hg hx.1).1 (Real.rpow_nonneg hx.1 k)]
  · apply intervalIntegral.integral_mono_on ht hi hk1
    exact fun x hx => mul_le_of_le_one_right (Real.rpow_nonneg hx.1 k) (kernel_bounds hg hx.1).2
theorem Range.pg (r : Range p) : p*gamma p=p-3+2 := by
  have hp := zero_lt_one.trans r.one
  rw [gamma,mul_sub,mul_one_div_cancel hp.ne']; ring
theorem Range.gmem (r : Range p) : gamma p ∈ Icc (0:ℝ) 1 := ⟨(gamma_pos r.one).le,by linarith only [r.g.2]⟩
end JointEntropy.PentCredit
