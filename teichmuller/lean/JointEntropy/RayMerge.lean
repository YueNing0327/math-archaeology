import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith

/-! Combine two ray estimates with their common interior interval.
Endpoints carry no Lebesgue mass. The empty interval needs no division. -/
open MeasureTheory Set
namespace Teichmuller

private theorem ray_decomp {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∫ t, f t) = (∫ t in Iic (-r), f t) + (∫ t in Ioo (-r) r, f t) + ∫ t in Ioi r, f t := by
  rw [← integral_add_compl (s := Iic r) measurableSet_Iic hf, compl_Iic,
    ← integral_Ioc_eq_integral_Ioo,
    ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf.integrableOn hf.integrableOn,
    Iic_union_Ioc_eq_Iic (neg_le_self hr)]

theorem ray_merge {A V : ℝ → ℝ} {r L R : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hA : ∀ x, 0 ≤ A x) (hV : ∀ x, 0 ≤ V x)
    (hi : Integrable A volume) (hj : Integrable V volume)
    (hpos : R + (∫ t in Ioi r, A t) ≤ ∫ t in Ioi r, V t)
    (hneg : L + (∫ t in Ioi r, A (-t)) ≤ ∫ t in Ioi r, V (-t)) :
    (∫⁻ t : ℝ, ENNReal.ofReal (if |t| < r then V t + (L+R)/(2*r) else A t)) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (V t) := by
  rw [integral_comp_neg_Ioi, integral_comp_neg_Ioi] at hneg
  rw [← ofReal_integral_eq_lintegral_ofReal hj (.of_forall hV)]
  rcases hr.eq_or_lt with h | hr'
  · subst r
    have hzero (t : ℝ) : ¬ |t| < 0 := not_lt.mpr (abs_nonneg t)
    simp only [hzero, ite_false]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hA)]
    apply ENNReal.ofReal_le_ofReal
    rw [ray_decomp (r := 0) le_rfl hi, ray_decomp (r := 0) le_rfl hj]
    simp only [neg_zero, Ioo_self, setIntegral_empty, add_zero] at hneg ⊢
    linarith only [hneg, hpos, hL, hR]
  let c := (L+R)/(2*r)
  let f (t : ℝ) := if |t| < r then V t + c else A t
  have hc : 0 ≤ c := div_nonneg (add_nonneg hL hR) (mul_nonneg (by norm_num) hr)
  have hf : Integrable f volume := by
    have hset : MeasurableSet {t : ℝ | |t| < r} :=
      measurableSet_lt continuous_abs.measurable measurable_const
    have hsub : {t : ℝ | |t| < r} = Ioo (-r) r := by ext; simp [abs_lt]
    refine Integrable.piecewise hset.nullMeasurableSet
      (f := fun t => V t + c) (g := A) ?_ hi.integrableOn
    rw [hsub]
    exact hj.integrableOn.add (integrableOn_const measure_Ioo_lt_top.ne)
  have hf0 (t : ℝ) : 0 ≤ f t := by
    unfold f
    split
    · exact add_nonneg (hV t) hc
    · exact hA t
  have hleft : (∫ t in Iic (-r), f t) = ∫ t in Iic (-r), A t := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    exact ite_eq_right (fun h => (abs_lt.mp h).1.not_ge ht)
  have hright : (∫ t in Ioi r, f t) = ∫ t in Ioi r, A t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact ite_eq_right (fun h => (abs_lt.mp h).2.not_ge (mem_Ioi.mp ht).le)
  have hmiddle : (∫ t in Ioo (-r) r, f t) = (∫ t in Ioo (-r) r, V t) + (L+R) := by
    have he : EqOn f (fun t => V t + c) (Ioo (-r) r) :=
      fun _ ht => ite_eq_left (abs_lt.mpr ht)
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add hj.integrableOn
      (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
      Real.volume_real_Ioo_of_le (neg_le_self hr), smul_eq_mul, sub_neg_eq_add, ← two_mul,
      show (2*r)*c = L+R from mul_div_cancel₀ _ (mul_pos (by norm_num) hr').ne']
  change (∫⁻ t : ℝ, ENNReal.ofReal (f t)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall hf0)]
  apply ENNReal.ofReal_le_ofReal
  rw [ray_decomp hr hf, ray_decomp hr hj, hleft, hright, hmiddle]
  linarith only [hneg, hpos]

end Teichmuller
