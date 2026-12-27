import JointEntropy.TransferDefs

/-! Exact homogeneity of the physical root cost at a fixed base. -/

open MeasureTheory
namespace JointEntropy.Grid

variable {d m : ℕ} {p a : ℝ} {c : Pt d}

theorem zoom_nonneg (p : ℝ) (hc : 0 ≤ c) (ha : 0 < a) : 0 ≤ zoom p c a :=
  fun j => div_nonneg (hc j) (Real.rpow_nonneg ha.le p)

theorem powerSum_zoom (p : ℝ) (c : Pt d) (a : ℝ) (u : Pt d) :
    powerSum p (zoom p c a) u = powerSum p c u / a^p := by
  simp only [powerSum, zoom, div_mul_eq_mul_div, Finset.sum_div]

theorem rootCost_scale (hp : 1 < p) (hc : 0 ≤ c) (ha : 0 < a)
    {v : ℝ} (hv : 0 ≤ v) (u : Pt d) :
    a * rootCost p (zoom p c a) v u = rootCost p c (a*v) u := by
  have hap := Real.rpow_pos_of_pos ha p
  have hsum := add_nonneg (Real.rpow_nonneg hv p)
    (div_nonneg (powerSum_nonneg p hc u) hap.le)
  have hbase : (a*v)^p + powerSum p c u = a^p * (v^p + powerSum p c u / a^p) := by
    rw [Real.mul_rpow ha.le hv, mul_add, mul_div_cancel₀ _ hap.ne']
  rw [rootCost, rootCost, powerSum_zoom, hbase, Real.mul_rpow hap.le hsum,
    one_div, Real.rpow_rpow_inv ha.le (zero_lt_one.trans hp).ne']

/-- Only heights are scaled, so there is no factor for the base measure. -/
theorem graphPay_scale (hp : 1 < p) (hc : 0 ≤ c) (ha : 0 < a)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    a*graphPay p (zoom p c a) E v = graphPay p c E (fun x => a*v x) := by
  rw [graphPay, graphPay, weightSum_eq, weightSum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold avg
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => rootCost_scale hp hc ha (hv x) (point x u))

end JointEntropy.Grid
