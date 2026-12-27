import JointEntropy.StableDefs

/-! Positive row multipliers commute with diagonal box normalization.
Each physical row cost and each outgoing marginal acquires precisely
one factor of the multiplier, not its p-th power. -/

open MeasureTheory
namespace Teichmuller.Mix

variable {n : ℕ} {a : Table n} {p : ℝ} {s u : Point n}

theorem reprice_pos (ha : Positive a) (p : ℝ) (hu : ∀ i, 0 < u i) :
    Positive (reprice a p u) :=
  fun i j => mul_pos (Real.rpow_pos_of_pos (hu i) _) (ha i j)

theorem reprice_scaled (a : Table n) (p : ℝ) (s u : Point n) :
    scaledTable (reprice a p u) p s = reprice (scaledTable a p s) p u := by
  funext i j
  exact mul_assoc _ _ _

theorem reprice_weight (ha : Positive a) (hp : 1 < p) (hu : ∀ i, 0 < u i)
    (i : Fin n) (x : Point n) :
    weight (reprice a p u) p i x = u i * weight a p i x := by
  calc
    _ = weight a p i (u i • x) := by
      unfold weight
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [reprice, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hu i),
        Real.mul_rpow (hu i).le (abs_nonneg _)]
      ring
    _ = _ := by rw [weight_smul ha.nonneg hp.le, abs_of_pos (hu i)]

/-- Split the real power using nonnegativity of the weight, also when
the weight vanishes. Only the strictly positive multiplier uses rpow_add. -/
theorem reprice_edgeValue (ha : Positive a) (hp : 1 < p) (hu : ∀ i, 0 < u i)
    (i j : Fin n) (x : Point n) :
    edgeValue (reprice a p u) p i j x = u i * edgeValue a p i j x := by
  have he : u i ^ p * u i ^ (1-p) = u i := by
    rw [← Real.rpow_add (hu i), add_sub_cancel, Real.rpow_one]
  rw [edgeValue, edgeValue, reprice_weight ha hp hu,
    Real.mul_rpow (hu i).le (weight_nonneg ha.nonneg p i x), reprice]
  conv => rhs; rw [← he]
  ring

theorem reprice_marginal (ha : Positive a) (hp : 1 < p) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, 0 < u i) (i j : Fin n) :
    marginal (scaledTable (reprice a p u) p s) p i j =
      u i * marginal (scaledTable a p s) p i j := by
  rw [reprice_scaled, marginal, marginal]
  by_cases h : j = i
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, edgeMean, edgeMean, faceAvg, faceAvg,
      funext (reprice_edgeValue (scaled_positive ha p hs) hp hu i j),
      integral_const_mul, mul_div_assoc]

theorem reprice_pay (ha : Positive a) (hp : 1 < p) (hs : ∀ i, 0 < s i)
    (hu : ∀ i, 0 < u i) (E : Region n) (i : Fin n) :
    flowPay (reprice a p u) p s E i = u i * flowPay a p s E i := by
  rw [flowPay, flowPay, reprice_scaled, rowMean, rowMean, faceAvg, faceAvg,
    funext (reprice_weight (scaled_positive ha p hs) hp hu i),
    funext (reprice_weight ha hp hu i), integral_const_mul, integral_const_mul,
    mul_div_assoc, mul_div_assoc, mul_sub]

end Teichmuller.Mix

