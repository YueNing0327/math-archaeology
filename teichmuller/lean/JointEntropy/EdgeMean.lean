import JointEntropy.FlowDefs

/-! The entries of the marginal matrix are averages of the off-diagonal
terms in the pointwise decomposition of the row weight. The identities
below do not require stationarity or a minimizing box. -/
noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ}

theorem edgeValue_nonneg (ha : Positive a) (p : ℝ) (i j : Fin n) (x : Point n) :
    0 ≤ edgeValue a p i j x :=
  mul_nonneg (mul_nonneg (ha i j).le (Real.rpow_nonneg (abs_nonneg _) _))
    (Real.rpow_nonneg (weight_nonneg ha.nonneg p i x) _)

/-- At zero weight the entire sum vanishes, including when p = 1. -/
theorem edgeValue_sum (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    ∑ j, edgeValue a p i j x = weight a p i x := by
  have hp0 := zero_lt_one.trans_le hp
  have hn : 0 ≤ ∑ j, a i j * |x j| ^ p :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha i j).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hw : weight a p i x ^ p = ∑ j, a i j * |x j| ^ p := by
    rw [weight, one_div, Real.rpow_inv_rpow hn hp0.ne']
  unfold edgeValue
  rw [← Finset.sum_mul, ← hw]
  rcases (weight_nonneg ha.nonneg p i x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp0.ne', zero_mul]
  · rw [← Real.rpow_add h, add_sub_cancel, Real.rpow_one]

theorem edgeValue_le_weight (ha : Positive a) (hp : 1 ≤ p) (i j : Fin n) (x : Point n) :
    edgeValue a p i j x ≤ weight a p i x :=
  (Finset.single_le_sum (f := fun k => edgeValue a p i k x)
    (fun k _ => edgeValue_nonneg ha p i k x) (Finset.mem_univ j)).trans_eq
    (edgeValue_sum ha hp i x)

theorem edgeValue_integrable (ha : Positive a) (hp : 1 ≤ p) (i j : Fin n) :
    Integrable (edgeValue a p i j) (boxFace (-1) 1 i 1) := by
  have hw : Integrable (weight a p i) (boxFace (-1) 1 i 1) :=
    boxFace_weight_integrable hp i (by change (1 : ℝ) ∈ Icc (-1) 1; norm_num)
  have hm : Measurable (edgeValue a p i j) :=
    (measurable_const.mul ((continuous_apply j).abs.measurable.pow_const p)).mul
      ((weight_continuous a hp i).measurable.pow_const (1-p))
  exact hw.mono_nonneg hm.aestronglyMeasurable (.of_forall (edgeValue_nonneg ha p i j))
    (.of_forall (edgeValue_le_weight ha hp i j))

theorem marginal_nonneg (ha : Positive a) (_hp : 1 ≤ p) (i j : Fin n) :
    0 ≤ marginal a p i j := by
  unfold marginal
  split
  · exact le_rfl
  · exact div_nonneg (integral_nonneg (edgeValue_nonneg ha p i j)) measureReal_nonneg

theorem logSlope_integrable (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (d : Point n) :
    Integrable (logSlope a p i d) (boxFace (-1) 1 i 1) := by
  unfold logSlope
  exact integrable_finsetSum _ (fun j _ => (edgeValue_integrable ha hp i j).mul_const (d j - d i))

theorem logSlope_avg (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (d : Point n) :
    faceAvg (-1) 1 i 1 (logSlope a p i d) = ∑ j, marginal a p i j * (d j - d i) := by
  unfold faceAvg logSlope
  rw [integral_finsetSum _ (fun j _ => (edgeValue_integrable ha hp i j).mul_const _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, marginal]
  by_cases hij : j = i
  · simp [hij]
  · rw [ite_eq_right hij, edgeMean, faceAvg, div_mul_eq_mul_div]

theorem rowMean_eq (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) :
    rowMean a p i = edgeMean a p i i + ∑ j, marginal a p i j := by
  have h : rowMean a p i = ∑ j, edgeMean a p i j := by
    unfold rowMean edgeMean faceAvg
    simp_rw [← edgeValue_sum ha hp i]
    rw [integral_finsetSum _ (fun j _ => edgeValue_integrable ha hp i j), Finset.sum_div]
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (marginal a p i) (Finset.mem_univ i)]
  rw [show marginal a p i i = 0 by simp [marginal], zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j hj =>
    (ite_eq_right (Finset.mem_erase.mp hj).1).symm)

end Teichmuller
