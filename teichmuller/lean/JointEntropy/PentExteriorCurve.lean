import JointEntropy.PentProjectionTariff
import JointEntropy.PentPoolLimit

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

/-- Geometric sum majorizing the true discount density after scaling by Z. -/
def curve (t : ℝ) := 0.894 * ∑ k ∈ Finset.range 10, (t⁻¹)^(k+1)
theorem curve_meas : Measurable curve := by
  unfold curve; fun_prop

theorem curve_nn (ht : 0 < t) : 0 ≤ curve t := by unfold curve; positivity

theorem curve_anti : AntitoneOn curve (Ioi 0) := by
  intro a ha b hb hab
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hb)) (inv_anti₀ (show 0 < a from ha) hab) _) (by norm_num)

theorem curve_cap (ht : 1 ≤ t) : curve t ≤ 8.94 := by
  have h := curve_anti (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (zero_lt_one.trans_le ht)) ht
  exact h.trans (by norm_num [curve])

theorem curve_major (hp : p ∈ Ioc (1:ℝ) 9.411) {z y : ℝ}
    (hz : 0 < z) (hzy : z < y) (hzZ : z ≤ Z) (hZ : 0 < Z) (hy : Z ≤ y) :
    ω p (1-z/y)/(y-z) ≤ curve (y/Z)/Z := by
  have hy₀ := hZ.trans_le hy
  have hu : z/y ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hz.le hy₀.le,(div_le_one hy₀).mpr hzy.le⟩
  have hw : ω p (1-z/y) ≤ 0.894 * (1-(z/y)^10) := by
    rw [ω,sub_sub_cancel]
    have hp₀ := zero_lt_one.trans hp.1
    have hpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hz hy₀) hu.2 (show p ≤ (10:ℕ) by norm_num; linarith only [hp.2])
    rw [Real.rpow_natCast] at hpow
    exact mul_le_mul (by linarith only [one_div_le_one_div_of_le hp₀ hp.2])
      (sub_le_sub_left hpow _) (sub_nonneg.mpr (Real.rpow_le_one hu.1 hu.2 hp₀.le)) (by norm_num)
  have iden : 1-(z/y)^10 = (y-z)/y * ∑ k ∈ Finset.range 10, (z/y)^k := by
    rw [sub_div,div_self hy₀.ne',mul_comm,geom_sum_mul_neg]
  have he : curve (y/Z)/Z = 0.894 / y * ∑ k ∈ Finset.range 10, (Z/y)^k := by
    simp only [curve,inv_div,pow_succ,← Finset.sum_mul]
    field_simp
  rw [iden] at hw
  rw [he]
  refine (div_le_div_of_nonneg_right hw (sub_nonneg.mpr hzy.le)).trans ?_
  rw [show 0.894 * ((y-z)/y * ∑ k ∈ Finset.range 10, (z/y)^k)/(y-z) =
    0.894 / y * ∑ k ∈ Finset.range 10, (z/y)^k by have hd := sub_pos.mpr hzy; field_simp]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ hu.1 (div_le_div_of_nonneg_right hzZ hy₀.le) _) (by positivity)

def primitive (b : ℝ) := 0.894 * (log b + ∑ k ∈ Finset.range 9,
  (1 - (b⁻¹)^(k+1))/((k:ℝ)+1))

theorem curve_integral {b : ℝ} (hb : 1 ≤ b) :
    (∫ t in Ioo (1:ℝ) b, curve t) = primitive b := by
  have hpos : (0:ℝ) ∉ Set.uIcc 1 b := by rw [Set.uIcc_of_le hb]; simp
  have hi (k : ℕ) : IntegrableOn (fun t : ℝ => (t⁻¹)^(k+1)) (Ioo 1 b) := by
    have h : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 1 b) :=
      continuousOn_id.inv₀ fun _ h => (zero_lt_one.trans_le h.1).ne'
    exact (h.pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold curve primitive
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => hi k),Finset.sum_range_succ']
  simp only [zero_add,pow_one,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb,integral_inv hpos,div_one]
  rw [add_comm _ (log b)]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (fun t : ℝ => (t⁻¹)^(k+1+1)) = fun t => t^(-((k:ℤ)+1+1)) := by
    ext t; rw [zpow_neg]; norm_cast; rw [inv_pow]
  rw [he,integral_zpow (.inr ⟨by omega,hpos⟩),show -((k:ℤ)+1+1)+1 = -((k:ℤ)+1) by omega,
    zpow_neg,one_zpow]
  rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,zpow_natCast,← inv_pow,show ((-(((k+1:ℕ):ℤ)+1):ℤ):ℝ)+1 = -((k:ℝ)+1) by push_cast; ring,div_neg_eq_neg_div,← neg_div,neg_sub]


theorem first_tangent : primitive 1.7 - (1.7-1)*curve 1.7 ≤ 1.33 ∧ curve 1.7 ≤ 1.28 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.7^4/2^3)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
  norm_num [primitive,curve,Finset.sum_range_succ] at h ⊢
  linarith only [h,Real.log_two_lt_d9]

theorem last_tangent : primitive 14 - (14-1)*curve 14 ≤ 4 ∧ curve 14 ≤ 0.07 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 14/2^4)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h
  norm_num [primitive,curve,Finset.sum_range_succ] at h ⊢
  linarith only [h,Real.log_two_lt_d9]

end JointEntropy.Grid.PentExterior
