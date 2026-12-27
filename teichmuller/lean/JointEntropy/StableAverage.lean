import JointEntropy.StableDefs
import JointEntropy.StableProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Lift pointwise convergence of random row prices to integration on an
arbitrary s-finite measure space. No fixed probability space across N
is needed. The single direction 1 controls the whole sequence. -/
noncomputable section
open MeasureTheory Filter Function
open scoped Topology
namespace Teichmuller.Mix

variable {n N : ℕ} {p q C : ℝ} {a : Table n}

/-- Zero samples are allowed: only nonnegativity, not strict positivity,
is used to bound the mixed row price. -/
private theorem sample_nonneg (ha : Positive a) (p q : ℝ) (ω : Draw n N) :
    0 ≤ drawTable p q a ω := by
  intro i j
  refine mul_nonneg (Real.rpow_nonneg (ha i j).le _)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_)
  exact Finset.sum_nonneg fun _ _ => zero_le_one.trans (le_max_right _ _)

private theorem sample_bound (ha : Positive a) (hq : 1 ≤ q)
    (i : Fin n) (ω : Draw n N) (x : Point n) :
    weight (drawTable p q a ω) q i x ≤ weight (drawTable p q a ω) q i 1 * ‖x‖ := by
  simpa only [weight, Pi.one_apply, abs_one, Real.one_rpow, mul_one] using
    weight_le_norm (sample_nonneg ha p q ω) hq i x

private theorem sample_measurable {X : Type*} [MeasurableSpace X] {f : X → Point n}
    (hm : Measurable f) (a : Table n) (p q : ℝ) (i : Fin n) :
    Measurable (fun z : Draw n N × X => weight (drawTable p q a z.1) q i (f z.2)) := by
  unfold weight drawTable block
  fun_prop

theorem weight_average (ha : Positive a) (hp : 1 < p) (hpq : p < q) (i : Fin n)
    (hi : ∀ (N : ℕ) (x : Point n),
      Integrable (fun ω : Draw n N => weight (drawTable p q a ω) q i x) (law (p/q) n N))
    (hl : ∀ x : Point n,
      Tendsto (fun N : ℕ => ∫ ω : Draw n N, weight (drawTable p q a ω) q i x ∂law (p/q) n N)
        atTop (𝓝 (C * weight a p i x)))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {f : X → Point n}
    (hf : Integrable f μ) (hm : Measurable f) :
    (∀ N : ℕ, Integrable (fun ω : Draw n N =>
      ∫ x, weight (drawTable p q a ω) q i (f x) ∂μ) (law (p/q) n N)) ∧
    Tendsto (fun N : ℕ => ∫ ω : Draw n N, (∫ x, weight (drawTable p q a ω) q i (f x) ∂μ)
      ∂law (p/q) n N) atTop (𝓝 (C * ∫ x, weight a p i (f x) ∂μ)) := by
  have hq := (hp.trans hpq).le
  have hp0 := zero_lt_one.trans hp
  have hθ := div_pos hp0 (hp0.trans hpq)
  let W (N : ℕ) (ω : Draw n N) (x : X) := weight (drawTable p q a ω) q i (f x)
  have hpos (N : ℕ) (ω : Draw n N) (x : X) : 0 ≤ W N ω x :=
    weight_nonneg (sample_nonneg ha p q ω) _ _ _
  have joint (N : ℕ) : Integrable (uncurry (W N)) ((law (p/q) n N).prod μ) := by
    have hj := sample_measurable (N := N) hm a p q i
    change Measurable (uncurry (W N)) at hj
    exact ((hi N 1).mul_prod hf.norm).mono_nonneg hj.aestronglyMeasurable
      (.of_forall fun z => hpos N z.1 z.2)
      (.of_forall fun z => sample_bound (p := p) ha hq i z.1 (f z.2))
  refine ⟨fun N => (joint N).integral_prod_left, ?_⟩
  have swap (N : ℕ) : (∫ ω, ∫ x, W N ω x ∂μ ∂law (p/q) n N) =
      ∫ x, ∫ ω, W N ω x ∂law (p/q) n N ∂μ := by
    have := law_prob hθ n N
    exact integral_integral_swap (joint N)
  change Tendsto (fun N => ∫ ω, ∫ x, W N ω x ∂μ ∂law (p/q) n N) _ _
  simp_rw [swap, ← integral_const_mul]
  obtain ⟨K, hK⟩ := (hl 1).bddAbove_range
  refine tendsto_integral_of_dominated_convergence (fun x => K * ‖f x‖)
    ?_ (hf.norm.const_mul K) ?_ (.of_forall fun x => hl (f x))
  · intro N
    have := law_prob hθ n N
    exact (joint N).integral_prod_right.aestronglyMeasurable
  · intro N
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => hpos N ω x))]
    have hb := integral_mono (hi N (f x)) ((hi N 1).mul_const ‖f x‖)
      (fun ω => sample_bound (p := p) ha hq i ω (f x))
    rw [integral_mul_const] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (hK (Set.mem_range_self N)) (norm_nonneg _))

end Teichmuller.Mix
