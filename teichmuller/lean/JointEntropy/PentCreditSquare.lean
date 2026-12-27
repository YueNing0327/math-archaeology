import JointEntropy.PentCreditDemand

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {x w m b : ℝ}
def slice (p m x : ℝ) := kernel p (gamma p) (x/m)
theorem slice_cont (r : Range p) (m : ℝ) : Continuous (slice p m) :=
  (kernel_cont r _).comp (continuous_id'.div_const m)
theorem slice_mem (r : Range p) (m x : ℝ) : slice p m x ∈ Icc (0:ℝ) 1 := by
  unfold slice kernel; exact disc_mem r (Real.rpow_nonneg (abs_nonneg _) _)
theorem slice_int (r : Range p) (hm : 0 < m) (ht : 0 < t) (hu : t ≤ 2/3) :
    1.03*m ≤ ∫ x in posI (m/t), slice p m x := by
  have hi : t ≤ 1 := by linarith
  have hk := (tail_bounds r r.gmem (by linarith only [r.lo] : 0 ≤ p-3) ht.le).2
  rw [show p-3+1=p-2 by ring] at hk
  have he := Real.rpow_le_rpow_of_exponent_ge ht hi (show ((7:ℕ):ℝ) ≤ p-2 by norm_num;linarith only [r.lo])
  rw [Real.rpow_natCast] at he
  have hb : tail p (gamma p) (p-3) t ≤ 0.011 := hk.trans ((div_le_iff₀ (by linarith only [r.lo])).mpr (by
    linarith only [he,pow_le_pow_left₀ ht.le hu 7,r.lo]))
  unfold slice
  rw [seg_eq (div_pos hm ht).le,intervalIntegral.integral_comp_div _ hm.ne',zero_div,
    show m/t/m=t⁻¹ by field_simp,smul_eq_mul,reflect r (by linarith only [r.lo]) r.pg ht hi,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb,(mass_total r).1]) hm.le
theorem slice_le (r : Range p) (hm : 0 < m) (hh : m ≤ h) (hx : 0 < x) (hz : 0 < z) :
    slice p m x * slice p m z ≤ drop p h (x^p+z^p) := by
  refine le_trans ?_ (drop_mono r hm.le hh (by positivity))
  rw [drop,ite_eq_right hm.ne',disc,add_div,slice,slice,kernel,kernel,abs_of_pos (div_pos hx hm),
    abs_of_pos (div_pos hz hm),Real.div_rpow hx.le hm.le,Real.div_rpow hz.le hm.le,
    ←Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr (gamma_pos r.one).le)
  linarith only [show (0:ℝ) ≤ x^p/m^p*(z^p/m^p) by positivity]
theorem cut_square (r : Range p) (hh : 0 ≤ h) (hm : 0 < m) (hl : m ≤ h)
    (hb : m/(2/3) ≤ 1) (hw : m/(2/3) ≤ w) :
    0.53*m^2 ≤ plane 1 w (cut p h) := by
  let b := m/(2/3)
  have ht := (cut_nice r hh w).short hb hw
  have hs : Nice b b (fun x z => drop p h (x^p+z^p)) := by
    constructor
    · unfold Function.uncurry drop disc; simp only [ite_eq_right (hm.trans_le hl).ne']; fun_prop
    exact fun x hx z hz => drop_mem r hh (add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hz.1.le _))
  have hv : Nice b b (fun x z => slice p m x*slice p m z) := by
    constructor
    · exact (((slice_cont r m).comp continuous_fst).mul ((slice_cont r m).comp continuous_snd)).measurable
    intro x _ z _
    exact ⟨mul_nonneg (slice_mem r m x).1 (slice_mem r m z).1,
      (mul_le_of_le_one_right (slice_mem r m x).1 (slice_mem r m z).2).trans (slice_mem r m x).2⟩
  have hu := hv.mono hs (fun x hx z hz => slice_le r hm hl hx.1 hz.1)
  have he : plane b b (fun x z => drop p h (x^p+z^p)) - plane b b (cut p h) = plane b b (cut p h) := by
    rw [← hs.sub ht, ht.swap]
    apply setIntegral_congr_fun measurableSet_Ioo; intro x hx
    apply setIntegral_congr_fun measurableSet_Ioo; intro z hz
    have hx0 := hx.1; have hz0 := hz.1
    dsimp only [cut,ordinary]; rw [add_comm (z^p)]; field_simp; ring
  have hy : plane b b (fun x z => slice p m x * slice p m z) = (∫ x in posI b, slice p m x)^2 := by
    rw [plane,sq]; simp_rw [integral_const_mul,integral_mul_const]
  have hl1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1.03*m) (slice_int r hm (by norm_num : (0:ℝ)<2/3) le_rfl) 2
  rw [hy] at hu
  have hr := (cut_nice r hh w).restrict hb hw
  change (1.03*m)^2 ≤ (∫ x in posI b, slice p m x)^2 at hl1
  change plane b b (cut p h) ≤ _ at hr
  linarith only [hl1,hu,he,hr,sq_nonneg m]
end JointEntropy.PentCredit
