import JointEntropy.StableProduct

/-! Bounds independent of the number of samples. The base Pareto law
has infinite first moment, so use the transform before taking limits. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller.Mix

variable {n : ℕ} {θ a : ℝ} {v : Point n}

private theorem residual_pow (N : ℕ) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    1 - (1-x)^N ≤ N*x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.cast_succ]
    have ht : (1-x)^N ≤ 1 := pow_le_one₀ (sub_nonneg.mpr h.2) (sub_le_self _ h.1)
    linarith only [ih, mul_nonneg h.1 (sub_nonneg.mpr ht)]

theorem residual_sum (N : ℕ) (s : Finset (Fin n)) (w : Point n)
    (h : ∀ j, w j ∈ Icc (0:ℝ) 1) :
    (1 - ∏ j ∈ s, (1 - w j)^N) ∈ Icc (0:ℝ) (min 1 (∑ j ∈ s, N*w j)) := by
  have hn (j : Fin n) : 0 ≤ 1-w j := sub_nonneg.mpr (h j).2
  have ht (j : Fin n) : (1-w j)^N ≤ 1 := pow_le_one₀ (hn j) (sub_le_self _ (h j).1)
  have hl (s : Finset (Fin n)) : (∏ j ∈ s, (1-w j)^N) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => pow_nonneg (hn j) _) fun j _ => ht j
  refine ⟨sub_nonneg.mpr (hl s), le_min (sub_le_self _
    (Finset.prod_nonneg fun j _ => pow_nonneg (hn j) _)) ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    linarith only [ih, residual_pow N (h j),
      mul_nonneg (sub_nonneg.mpr (ht j)) (sub_nonneg.mpr (hl s))]

theorem power_nonneg (θ : ℝ) (hv : 0 ≤ v) : 0 ≤ power θ v :=
  Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hv j) _

theorem total_nonneg (θ : ℝ) (hv : 0 ≤ v) {N : ℕ} (ω : Draw n N) :
    0 ≤ total θ v ω :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (hv j) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ => zero_le_one.trans (le_max_right _ _)))

theorem residual_measurable (hθ : 0 < θ) (v : Point n) (N : ℕ) :
    Measurable (residual θ N v) := by
  have := pareto_prob hθ
  have hm : Measurable (gap θ) := by
    exact (show Measurable (Function.uncurry fun z x : ℝ => wave (z * max x 1)) by
      unfold Function.uncurry wave; fun_prop).stronglyMeasurable.integral_prod_right.measurable
  unfold residual
  fun_prop

end Teichmuller.Mix
