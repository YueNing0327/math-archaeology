import JointEntropy.PentCreditMoments

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {x s : ℝ}
def marg (p a x : ℝ) := x^p*(a+x^p)^(-gamma p)
def axis (p s : ℝ) := ∫ x in (0:ℝ)..1, marg p (s^p) x
theorem marg_cont (r : Range p) (ha : 0 < a) : ContinuousOn (marg p a) (Icc 0 1) := by
  intro x hx
  have hp := zero_lt_one.trans r.one
  have hx0 := hx.1
  apply ContinuousAt.continuousWithinAt
  unfold marg; fun_prop (disch := first | exact Or.inl (by positivity) | exact Or.inr hp.le)
theorem marg_ii (r : Range p) (ha : 0 < a) : IntervalIntegrable (marg p a) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]; exact marg_cont r ha
theorem marg_scale (r : Range p) (hs : 0 < s) (hx : 0 ≤ x) :
    s*kernel p (gamma p) (x/s) = s^p*(s^p+x^p)^(-gamma p) := by
  have hp := zero_lt_one.trans r.one
  have h1 := Real.rpow_pos_of_pos hs p
  rw [kernel,abs_of_nonneg (div_nonneg hx hs.le),Real.div_rpow hx hs.le,
    show 1+x^p/s^p = (s^p+x^p)/s^p by field_simp,
    Real.div_rpow (by positivity) h1.le,← Real.rpow_mul hs.le,mul_neg p,r.pg,
    show p-3+2 = p-1 by ring,Real.rpow_neg hs.le,Real.rpow_sub_one hs.ne']
  field_simp
theorem marg_deriv (r : Range p) (hs : 0 < s) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => t*(s^p+t^p)^(1/p))
      (2*marg p (s^p) x+s*kernel p (gamma p) (x/s)) x := by
  have hp := zero_lt_one.trans r.one
  have hn : 0 < s^p+x^p := by positivity
  have hd := (hasDerivAt_id' x).mul (((Real.hasDerivAt_rpow_const (x := x) (Or.inr r.one.le)).const_add (s^p)).rpow_const
    (Or.inl hn.ne' : s^p+x^p ≠ 0 ∨ 1 ≤ 1/p))
  convert hd using 1
  rw [marg_scale r hs hx,marg]
  rw [show 1/p-1 = -gamma p by unfold gamma; ring,
    show (s^p+x^p)^(1/p) = (s^p+x^p)*(s^p+x^p)^(-gamma p) by
      rw [show 1/p=1 + -gamma p by unfold gamma; ring,Real.rpow_add hn,Real.rpow_one]]
  have he : x^(p-1)*x = x^p := by
    rw [← Real.rpow_add_one' hx (by linarith only [hp] : p-1+1 ≠ 0),sub_add_cancel]
  field_simp
  linear_combination -he
theorem axis_eq (r : Range p) (hs : 0 < s) (hu : s ≤ 1) :
    2*axis p s = (1+s^p)^(1/p) - s^2*(total p (gamma p) (p-3) - tail p (gamma p) (p-3) s) := by
  have hi := (marg_ii r (Real.rpow_pos_of_pos hs p)).const_mul 2
  have hc : Continuous (fun x => kernel p (gamma p) (x/s)) :=
    (kernel_cont r _).comp (continuous_id'.div_const s)
  have hj := (hc.intervalIntegrable (μ := volume) 0 1).const_mul s
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x hx => marg_deriv r hs (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)) (hi.add hj)
  simp only [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (kernel p (gamma p)) hs.ne',zero_div,one_div,smul_eq_mul,
    Real.one_rpow,one_mul,zero_mul,sub_zero] at hd
  rw [reflect r (by linarith only [r.lo]) r.pg hs hu,add_comm (s^p)] at hd
  unfold axis; rw [one_div]; linarith only [hd]
theorem axis_bounds (r : Range p) (hs : 0 < s) (hu : s ≤ 1) :
    axis p s ∈ Icc (0.5-0.531*s^2) (0.5-1.041/2*s^2+0.152*s^p) := by
  have hp := zero_lt_one.trans r.one
  have hm := mass_total r
  have hk : 0 ≤ p-3 := by linarith only [r.lo]
  have ht : 0 ≤ tail p (gamma p) (p-3) s := by
    apply intervalIntegral.integral_nonneg hs.le
    intro x hx; have hx0 := hx.1; unfold kernel; positivity
  have h1 := Real.one_le_rpow (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+s^p) (by positivity : 0 ≤ 1/p)
  have h2 := rpow_one_add_le_one_add_mul_self (show -1 ≤ s^p by have := Real.rpow_nonneg hs.le p; linarith)
    (by positivity : 0 ≤ 1/p) ((div_le_one hp).2 r.one.le)
  have h3 : 1/p ≤ 0.11 := (div_le_iff₀ hp).2 (by linarith only [r.lo])
  have h4 : 1/(p-2) ≤ 0.14 := (div_le_iff₀ (by linarith only [r.lo])).2 (by linarith only [r.lo])
  have he := axis_eq r hs hu
  have hd := mul_le_mul_of_nonneg_left (tail_bounds r r.gmem hk hs.le).2 (sq_nonneg s)
  rw [show p-3+1=p-2 by ring,←mul_div_assoc,show s^2*s^(p-2)=s^p by
    rw [←Real.rpow_two,←Real.rpow_add hs]; congr 1; ring] at hd
  rw [div_eq_mul_one_div] at hd
  have hn := Real.rpow_nonneg hs.le p
  constructor
  · linarith only [he,h1,mul_le_mul_of_nonneg_left (sub_le_self _ ht |>.trans hm.2) (sq_nonneg s),sq_nonneg s]
  · linarith only [he,h2,hd,mul_le_mul_of_nonneg_left hm.1 (sq_nonneg s),hn,
      mul_le_mul_of_nonneg_right h3 hn,mul_le_mul_of_nonneg_right h4 hn]
end JointEntropy.PentCredit
