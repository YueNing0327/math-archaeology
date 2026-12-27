import JointEntropy.StableParetoBase
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite products of independent Pareto samples. The exponential
transform is bounded by one, so these integrals do not presume finiteness
of even a first moment of an individual draw. -/
noncomputable section
open MeasureTheory Set
namespace Teichmuller.Mix

variable {θ : ℝ} {n : ℕ}

theorem law_prob (hθ : 0 < θ) (n N : ℕ) : IsProbabilityMeasure (law θ n N) := by
  have := pareto_prob hθ
  unfold law
  infer_instance

private theorem wave_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    (∫ x, wave (f x) ∂μ) = 1 - ∫ x, Real.exp (-f x) ∂μ := by
  have hi : Integrable (fun x => Real.exp (-f x)) μ := by
    refine Integrable.of_bound hm.neg.exp.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 x))
  unfold wave
  rw [integral_sub (integrable_const _) hi]
  simp

private theorem rate_nn (N : ℕ) : 0 ≤ rate θ N := Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The transform on one coordinate is the Nth power of the single-draw
transform. This identity includes N = 0. -/
theorem block_laplace (hθ : 0 < θ) (N : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x : Fin N → ℝ, Real.exp (-(z * block θ N x))
      ∂Measure.pi (fun _ => pareto θ)) = (1 - gap θ (rate θ N * z))^N := by
  have := pareto_prob hθ
  let q (s : ℝ) := rate θ N * z * max s 1
  have hq : Measurable q := measurable_const.mul (measurable_id'.max measurable_const)
  have hq0 (s : ℝ) : 0 ≤ q s :=
    mul_nonneg (mul_nonneg (rate_nn N) hz) (zero_le_one.trans (le_max_right _ _))
  have hw : (∫ s, Real.exp (-q s) ∂pareto θ) = 1 - gap θ (rate θ N * z) := by
    unfold gap
    rw [wave_mean hq hq0, sub_sub_cancel]
  have he (x : Fin N → ℝ) :
      Real.exp (-(z * block θ N x)) = ∏ i, Real.exp (-q (x i)) := by
    unfold block q
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring_nf
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow (ι := Fin N) (fun s => Real.exp (-q s)),
    Fintype.card_fin, hw]

/-- Factor the finite exponential transform and subtract it from the
integral of one. In particular this is not an interchange of an infimum
and an expectation. -/
theorem residual_eq {v : Point n} (hθ : 0 < θ) (hv : 0 ≤ v) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    residual θ N v t = ∫ ω : Draw n N, wave (t * total θ v ω) ∂law θ n N := by
  have := pareto_prob hθ
  have := law_prob hθ n N
  have hm : Measurable (fun ω : Draw n N => t * total θ v ω) := by
    unfold total block
    fun_prop
  have h0 (ω : Draw n N) : 0 ≤ t * total θ v ω := by
    refine mul_nonneg ht (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hv j) (mul_nonneg (rate_nn N) ?_))
    exact Finset.sum_nonneg fun i _ => zero_le_one.trans (le_max_right _ _)
  let g (j : Fin n) (x : Fin N → ℝ) := Real.exp (-(t * v j * block θ N x))
  have he (ω : Draw n N) :
      Real.exp (-(t * total θ v ω)) = ∏ j, g j (ω j) := by
    unfold g total
    rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
    simp only [mul_assoc]
  rw [wave_mean hm h0, residual, law]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (E := fun _ => Fin N → ℝ) g]
  refine congrArg (fun x : ℝ => 1 - x) (Finset.prod_congr rfl ?_)
  intro j _
  exact (block_laplace hθ N (mul_nonneg ht (hv j))).symm

end Teichmuller.Mix

