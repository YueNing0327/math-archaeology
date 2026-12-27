import JointEntropy.PentCreditMarginal

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {x s w b : ℝ}
abbrev posI (w : ℝ) := Ioo 0 w
abbrev mu (w : ℝ) : Measure ℝ := volume.restrict (posI w)
theorem seg_eq {f : ℝ → ℝ} (hw : 0 ≤ w) : (∫ x in posI w, f x) = ∫ x in (0:ℝ)..w, f x := by
  rw [intervalIntegral.integral_of_le hw,integral_Ioc_eq_integral_Ioo]
theorem seg_le {f g : ℝ → ℝ} (hw : 0 ≤ w) (hf : IntegrableOn f (posI w))
    (hg : Continuous g) (hle : ∀ x ∈ posI w, f x ≤ g x) :
    (∫ x in posI w, f x) ≤ ∫ x in (0:ℝ)..w, g x := by
  rw [←seg_eq hw]
  exact setIntegral_mono_on hf ((hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo hle
theorem seg_scale {f : ℝ → ℝ} (hw : 0 < w) :
    (∫ x in posI 1, f (w*x)) = (∫ z in posI w, f z)/w := by
  rw [seg_eq zero_le_one,seg_eq hw.le,intervalIntegral.integral_comp_mul_left f hw.ne',
    mul_zero,mul_one,smul_eq_mul,div_eq_inv_mul]
def ordinary (p x z : ℝ) := x^p/(x^p+z^p)
theorem ordin_eq (r : Range p) (hx : 0 < x) (hz : 0 ≤ z) :
    ordinary p x z = kernel p 1 (z/x) := by
  have hp := zero_lt_one.trans r.one
  rw [ordinary,kernel,abs_of_nonneg (div_nonneg hz hx.le),Real.div_rpow hz hx.le,Real.rpow_neg_one]
  have hxp := Real.rpow_pos_of_pos hx p
  rw [show 1+z^p/x^p=(x^p+z^p)/x^p by field_simp,inv_div]
theorem marg_eq (r : Range p) (hx : 0 < x) (hz : 0 ≤ z) :
    marg p (z^p) x = x*kernel p (gamma p) (z/x) := by
  rw [marg,marg_scale r hx hz,add_comm]
theorem ordin_strip (r : Range p) (hx : 0 < x) (hw : x ≤ w) :
    (∫ z in posI w, ordinary p x z) = x*(total p 1 (p-2) - tail p 1 (p-2) (x/w)) := by
  have hwp := hx.trans_le hw
  rw [setIntegral_congr_fun measurableSet_Ioo (show EqOn (ordinary p x) (fun z => kernel p 1 (z/x)) (posI w)
    from fun z hz => ordin_eq r hx hz.1.le),seg_eq hwp.le,intervalIntegral.integral_comp_div _ hx.ne',
    zero_div,smul_eq_mul,← inv_div,reflect r (by linarith only [r.lo] : 0 ≤ p-2) (by ring)
      (div_pos hx hwp) ((div_le_one hwp).mpr hw)]
theorem marg_strip (r : Range p) (hx : 0 < x) (hw : x ≤ w) :
    (∫ z in posI w, marg p (z^p) x) = x^2*(total p (gamma p) (p-3) - tail p (gamma p) (p-3) (x/w)) := by
  have hwp := hx.trans_le hw
  rw [setIntegral_congr_fun measurableSet_Ioo (show EqOn (fun z => marg p (z^p) x)
    (fun z => x*kernel p (gamma p) (z/x)) (posI w) from fun z hz => marg_eq r hx hz.1.le),
    seg_eq hwp.le,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div _ hx.ne',
    zero_div,smul_eq_mul,← inv_div,reflect r (by linarith only [r.lo]) r.pg
      (div_pos hx hwp) ((div_le_one hwp).mpr hw),sq,mul_assoc]
theorem tail_lo (r : Range p) (hx : x ∈ posI 1) (hw : 1 ≤ w) :
    (0.134*x^8 - 0.054*x^16)/w^8 ≤ tail p (gamma p) (p-3) (x/w) := by
  have hx0 := hx.1
  have hw0 := zero_lt_one.trans_le hw
  have hn := div_pos hx0 hw0
  have hu := (div_le_one hw0).mpr (hx.2.le.trans hw)
  have ht := (tail_bounds r r.gmem (by linarith only [r.lo] : 0 ≤ p-3) hn.le).1
  rw [show p-3+1=p-2 by ring,show p-3+p+1=2*p-2 by ring] at ht
  have hl := Real.rpow_le_rpow_of_exponent_ge hn hu (show p-2 ≤ ((8:ℕ):ℝ) by norm_num; linarith only [r.hi])
  have hh := Real.rpow_le_rpow_of_exponent_ge hn hu (show ((16:ℕ):ℝ) ≤ 2*p-2 by norm_num; linarith only [r.lo])
  rw [Real.rpow_natCast,div_pow] at hl hh
  have hs := hh.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hw (by decide : (8:ℕ) ≤ 16)))
  have h1 : 0.134 ≤ 1/(p-2) := (le_div_iff₀ (by linarith only [r.lo])).mpr (by linarith only [r.hi])
  have h2 : gamma p/(2*p-2) ≤ 0.054 := (div_le_iff₀ (by linarith only [r.lo])).mpr (by linarith only [r.g.2,r.lo])
  have h₁ := mul_le_mul h1 hl (by positivity) (one_div_nonneg.mpr (by linarith only [r.lo]))
  have h₂ := mul_le_mul h2 hs (by positivity) (by norm_num)
  rw [sub_div,mul_div_assoc,mul_div_assoc]
  rw [one_div,inv_mul_eq_div] at h₁
  rw [div_mul_eq_mul_div,mul_div_assoc] at h₂
  exact (sub_le_sub h₁ h₂).trans ht
end JointEntropy.PentCredit
