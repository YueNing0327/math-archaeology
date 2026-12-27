import JointEntropy.SiteDefs
import JointEntropy.SiteRates

/-! The pointwise support inequality for clipped-cube rates is the
two-point power-mean inequality, with weights in ratio 1 : Z.
It includes the degenerate case Z = 0. -/

open MeasureTheory Set
namespace JointEntropy.Grid.Site

variable {d : ℕ} {p t u : ℝ} {c : Pt d}

private theorem two_point {Z y : ℝ} (hp : 1 < p) (hZ : 0 ≤ Z) (hy : 0 ≤ y) :
    disc p Z + y * (Z * disc p Z) ≤ (1 + y^p * Z)^(1/p) := by
  have hp0 := zero_lt_one.trans hp
  have hz : 0 < 1+Z := by positivity
  have hx : 0 ≤ (1+y*Z)/(1+Z) := by positivity
  have ht : 0 ≤ 1+y^p*Z := by positivity
  have ha : 0 ≤ 1/(1+Z) := by positivity
  have hb : 0 ≤ Z/(1+Z) := by positivity
  have hab : 1/(1+Z)+Z/(1+Z) = 1 := by rw [← add_div, div_self hz.ne']
  have h := (convexOn_rpow hp.le).2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hy) ha hb hab
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at h
  rw [show 1/(1+Z) + Z/(1+Z)*y = (1+y*Z)/(1+Z) by ring,
    show 1/(1+Z) + Z/(1+Z)*y^p = (1+y^p*Z)/(1+Z) by ring] at h
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (inv_nonneg.mpr hp0.le)
  rw [Real.rpow_rpow_inv hx hp0.ne', Real.div_rpow ht hz.le,
    le_div_iff₀ (Real.rpow_pos_of_pos hz _)] at hr
  rw [disc, gamma, neg_sub, Real.rpow_sub_one hz.ne', one_div]
  exact le_trans (le_of_eq (by ring)) hr

private theorem coeffs_rescale (p : ℝ) (c : Pt d) (ht : 0 < t) (hu : 0 < u) (x : Pt d) :
    powerSum p (coeffs p c t) x = (t/u)^p * powerSum p (coeffs p c u) x := by
  rw [powerSum_coeffs, powerSum_coeffs, Real.div_rpow ht.le hu.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu p).ne']

private theorem point_support (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (hu : 0 < u)
    (x : Pt d) :
    disc p (powerSum p (coeffs p c u) x) + (t/u) * (∑ j, qPart p (coeffs p c u) x j) ≤
      rootCost p (coeffs p c t) 1 x := by
  simp only [qPart, ← Finset.sum_mul, rootCost, Real.one_rpow, coeffs_rescale p c ht hu x]
  exact two_point hp (powerSum_nonneg p (coeffs_nn p hc hu.le) x) (div_nonneg ht.le hu.le)

/-- Apply the integrated Euler identity after supporting the root at u. -/
theorem support (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (hu : t ≤ u) :
    base p c u - base p c t ≤ ∑ j, t*(unitRate p c j t - unitRate p c j u) := by
  have hu0 := ht.trans_le hu
  have hcu := coeffs_nn p hc hu0.le
  have hct := coeffs_nn p hc ht.le
  have hq (j : Fin d) (_ : j ∈ Finset.univ) := qPart_integrable hp hcu j
  have hi := (unit_integrable (disc_power_continuous hp hcu)).integrable
  have hj := (integrable_finsetSum _ hq).const_mul (t/u)
  have h := integral_mono (hi.add hj)
    (unit_integrable (rootCost_continuous hp (coeffs p c t) 1)).integrable
    (point_support hp hc ht hu0)
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj, integral_const_mul, integral_finsetSum _ hq, rootMean_euler hp hct] at h
  change gMean p (coeffs p c u) + t/u * (∑ j, qMean p (coeffs p c u) j) ≤
    gMean p (coeffs p c t) + ∑ j, qMean p (coeffs p c t) j at h
  have he (j : Fin d) : t*(unitRate p c j t - unitRate p c j u) =
      qMean p (coeffs p c t) j - t/u * qMean p (coeffs p c u) j := by
    rw [mul_sub, unitRate_eq hp c j ht.le, ← unitRate_eq hp c j hu0.le, ← mul_assoc,
      div_mul_cancel₀ _ hu0.ne']
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, base, base]
  linarith only [h]

end JointEntropy.Grid.Site
