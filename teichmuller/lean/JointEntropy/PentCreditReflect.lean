import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import JointEntropy.PentCreditAngleArea

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {g k : ℝ}
def kernel (p g x : ℝ) := (1+|x|^p)^(-g)
def tail (p g k x : ℝ) := ∫ t in (0:ℝ)..x, t^k * kernel p g t
def total (p g k : ℝ) := (∫ t in (0:ℝ)..1, kernel p g t) + tail p g k 1
theorem kernel_cont (r : Range p) (g : ℝ) : Continuous (kernel p g) := by
  have hp := zero_lt_one.trans r.one
  have h : Continuous (fun x : ℝ => 1+|x|^p) := by fun_prop (disch := positivity)
  exact h.rpow_const fun x => Or.inl (by positivity)
theorem tail_cont (r : Range p) (g : ℝ) (hk : 0 ≤ k) : Continuous (fun t : ℝ => t^k * kernel p g t) :=
  (continuous_id'.rpow_const fun _ => Or.inr hk).mul (kernel_cont r g)
theorem kernel_inv (r : Range p) (hk : p*g=k+2) (ht : 0 < t) :
    kernel p g t⁻¹ * (-(t^2)⁻¹) = -(t^k*kernel p g t) := by
  have hp := zero_lt_one.trans r.one
  have ht1 := Real.rpow_pos_of_pos ht p
  rw [kernel,kernel,abs_of_pos ht,abs_of_pos (inv_pos.mpr ht),Real.inv_rpow ht.le,
    show 1+(t^p)⁻¹=(1+t^p)/t^p by field_simp; ring,
    Real.div_rpow (by positivity) ht1.le,←Real.rpow_mul ht.le,mul_neg p, hk,Real.rpow_neg ht.le,
    Real.rpow_add ht,Real.rpow_two]
  field_simp
theorem reflect (r : Range p) (hk : 0 ≤ k) (he : p*g=k+2) (ht : 0 < t) (hu : t ≤ 1) :
    (∫ x in (0:ℝ)..t⁻¹, kernel p g x) = total p g k - tail p g k t := by
  have hc := kernel_cont r g
  have hn (x : ℝ) (hx : x ∈ uIcc t 1) : 0 < x := by
    rw [uIcc_of_le hu] at hx; exact ht.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ uIcc t 1) : HasDerivAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) x := by
    simpa [one_div,neg_div,Pi.inv_def] using (hasDerivAt_id' x).inv (hn x hx).ne'
  have hdc : ContinuousOn (fun x : ℝ => -(x^2)⁻¹) (uIcc t 1) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hn x hx).ne')).neg
  have hi := intervalIntegral.integral_comp_mul_deriv hd hdc hc
  have hi2 := intervalIntegral.integral_congr (μ := volume) (a := t) (b := 1)
    (fun x hx => kernel_inv r he (hn x hx))
  rw [intervalIntegral.integral_neg] at hi2
  simp only [Function.comp_apply,inv_one] at hi
  have hb := tail_cont r g hk
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hb.intervalIntegrable 0 t) (hb.intervalIntegrable t 1)
  have hl := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 t⁻¹) (hc.intervalIntegrable t⁻¹ 1)
  unfold total tail
  linarith only [hi,hi2,hj,hl]
end JointEntropy.PentCredit
