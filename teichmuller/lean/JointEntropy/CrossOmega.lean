import JointEntropy.CrossDefs

/-! High-scalar §1 (2). The two Bernoulli bounds use complementary
exponents 1/10 and 9/10. Multiplying before division keeps s = 1 in
the proof, without an inverse power at the origin. -/
open Set
namespace JointEntropy.Cross

private theorem gamma_eq : 1-1/P = γ := by norm_num [P, γ]

theorem omega_bounds {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    lower s ≤ ω P s ∧ ω P s ≤ upper s := by
  have hx := sub_nonneg.mpr hs.2
  have hneg : -1 ≤ -s := neg_le_neg hs.2
  have h₁ := rpow_one_add_le_one_add_mul_self hneg
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  have h₉ := rpow_one_add_le_one_add_mul_self hneg
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  rw [← sub_eq_add_neg] at h₁ h₉
  have h13 : (1-s)^P = (1-s)^13 * (1-s)^(1/10:ℝ) := by
    rw [show P = (13:ℝ)+1/10 by norm_num [P], Real.rpow_add' hx (by norm_num)]
    norm_num
  have h14 : (1-s)^P * (1-s)^(9/10:ℝ) = (1-s)^14 := by
    rw [← Real.rpow_add' hx (by norm_num [P]), show P+9/10 = (14:ℝ) by norm_num [P]]
    norm_num
  have hg : 0 ≤ γ := by norm_num [γ]
  rw [lower, upper, ω, gamma_eq]
  constructor
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hg
    rw [h13]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁]) (pow_nonneg hx _)
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hg
    rw [div_le_iff₀ (by positivity : 0 < 1+9*(1-s)), ← h14]
    linarith only [mul_le_mul_of_nonneg_left h₉ (Real.rpow_nonneg hx P)]

theorem omega_mono {x y : ℝ} (_hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    ω P x ≤ ω P y := by
  unfold ω
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.rpow_le_rpow (sub_nonneg.mpr hy) (sub_le_sub_left h _) (by norm_num [P])) _)
    (by norm_num [P])

theorem omega_le {p v : ℝ} (hp : p ∈ Ioc (1:ℝ) P) (hv : v ∈ Icc (0:ℝ) 1) :
    ω p v ≤ ω P v := by
  have hp0 := zero_lt_one.trans hp.1
  have hx := sub_nonneg.mpr hv.2
  have hx' := sub_le_self (1:ℝ) hv.1
  exact mul_le_mul (sub_le_sub_left (one_div_le_one_div_of_le hp0 hp.2) _)
    (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge' hx hx' hp0.le hp.2) _)
    (sub_nonneg.mpr (Real.rpow_le_one hx hx' hp0.le)) (by norm_num [P])

theorem omega_lip {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : ω P v ≤ (P-1)*v := by
  have he := one_add_mul_self_le_rpow_one_add (neg_le_neg hv.2) (by norm_num [P] : 1 ≤ P)
  rw [← sub_eq_add_neg] at he
  rw [ω]
  refine (mul_le_mul_of_nonneg_left (show 1-(1-v)^P ≤ P*v by linarith only [he])
    (by norm_num [P] : 0 ≤ 1-1/P)).trans_eq ?_
  unfold P
  ring

end JointEntropy.Cross
