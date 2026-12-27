import JointEntropy.Overlap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JointEntropy

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ : ℝ}

private theorem normalized_prob (h : 0 < α.real univ) :
    IsProbabilityMeasure ((α univ)⁻¹ • α) := by
  have h0 : α univ ≠ 0 := mt ((measureReal_eq_zero_iff (measure_ne_top α univ)).mpr) h.ne'
  exact ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩

private theorem normalized_int (h : 0 < α.real univ) (hv : Integrable v α) :
    Integrable v ((α univ)⁻¹ • α) := by
  have h0 : α univ ≠ 0 := mt ((measureReal_eq_zero_iff (measure_ne_top α univ)).mpr) h.ne'
  exact hv.smul_measure (ENNReal.inv_ne_top.mpr h0)

omit [IsFiniteMeasure α] in
private theorem normalized_eq (v : Y → ℝ) (α : Measure Y) :
    (∫ y, v y ∂(α univ)⁻¹ • α) = (α.real univ)⁻¹ * ∫ y, v y ∂α := by
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]

private theorem binary_int (hf : Measurable (uncurry f))
    (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1) :
    Integrable (uncurry f) (α.prod μ) := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
  filter_upwards with p
  rcases hf01 p.1 p.2 with h | h <;> simp [uncurry, h]

private theorem binary_entropy_int (hf : Measurable (uncurry f))
    (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hfI : ∀ y x, f y x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => Real.negMulLog (occ ν f x)) μ := by
  have hi : Integrable (occ ν f) μ := occ_integrable (binary_int hf hf01)
  refine Integrable.of_bound
    (Real.continuous_negMulLog.comp_aestronglyMeasurable hi.aestronglyMeasurable) 1 ?_
  filter_upwards with x
  obtain ⟨h0, h1⟩ := occ_mem_all (ν := ν) hfI x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg h0 h1)]
  exact (Real.negMulLog_le_one_sub_self h0).trans (sub_le_self _ h0)

private theorem binary_column (hf : Measurable (uncurry f))
    (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1) (x : X) :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ δ : Measure Y, occ δ f x = δ.real S := by
  let S := {y | f y x = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (show Measurable (fun y => f y x) from hf.comp measurable_prodMk_right) measurable_const
  refine ⟨S, hS, fun δ => ?_⟩
  have hfun : (fun y => f y x) = S.indicator (1 : Y → ℝ) := by
    funext y
    rcases hf01 y x with h | h <;> simp [S, h, Set.indicator]
  unfold occ
  rw [hfun, integral_indicator_one hS]

private theorem pair_rescale (a b m ρ : ℝ) {γ : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    γ * m * diffCost (1/2) ρ (m⁻¹ * a) (m⁻¹ * b) =
      (1/2 : ℝ) * (γ*a) * (1 - (γ*b)/(γ*m)) +
      ρ * (γ*b) * (1 - (γ*a)/(γ*m)) := by
  unfold diffCost
  field_simp

/-- Pair two finite positive measures of equal mass.  Their conditional row
laws are independent; both directed costs use the same pair. The constant γ is the
height-kernel prefactor and C the allowed entropy coefficient. The common
mass is restored only once, and the zero-mass case needs no division. -/
theorem pair_bound_weighted {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hf : Measurable (uncurry f))
    (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hvα : Integrable v α) (hvβ : Integrable v β)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (hm : α.real univ = β.real univ)
    (hc : ∀ S : Set Y, MeasurableSet S →
      let A := γ * α.real S
      let B := γ * β.real S
      let M := γ * α.real univ
      (1/2 : ℝ)*A*(1-B/M) + ρ*B*(1-A/M) ≤ C*Real.negMulLog (ν.real S)) :
    γ * ((∫ y, v y ∂α) - ∫ y, v y ∂β) ≤
      C * (∫ x, Real.negMulLog (∫ y, f y x ∂ν) ∂μ) := by
  have hfI (y x) : f y x ∈ Icc (0 : ℝ) 1 := by
    rcases hf01 y x with h | h <;> simp [h]
  rcases (measureReal_nonneg (μ := α) (s := univ)).eq_or_lt with h0 | hpos
  · have ha : α = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top α univ)).mp h0.symm)
    have hb : β = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top β univ)).mp (h0.trans hm).symm)
    rw [ha, hb, sub_self, mul_zero]
    refine mul_nonneg hC (integral_nonneg fun x => ?_)
    exact Real.negMulLog_nonneg (occ_mem_all hfI x).1 (occ_mem_all hfI x).2
  have hposβ : 0 < β.real univ := hm ▸ hpos
  let π := (α univ)⁻¹ • α
  let τ := (β univ)⁻¹ • β
  have : IsProbabilityMeasure π := normalized_prob hpos
  have : IsProbabilityMeasure τ := normalized_prob hposβ
  have hπ : Integrable (uncurry f) (π.prod μ) := binary_int hf hf01
  have hτ : Integrable (uncurry f) (τ.prod μ) := binary_int hf hf01
  have hrow : ∀ᵐ y ∂π, ∀ᵐ z ∂τ, v y - v z ≤
      ∫ x, diffCost (1/2) ρ (f y x) (f z x) ∂μ := by
    filter_upwards with y
    filter_upwards with z
    have hid (a b : ℝ) : diffCost (1/2) ρ a b = a * (1-b)/2 + ρ*b*(1-a) := by
      unfold diffCost; ring
    simpa only [hid] using hgeo y z
  have hp := overlap_pair hπ hτ hfI hfI (normalized_int hpos hvα) (normalized_int hposβ hvβ) hrow
  have hcost : Integrable (fun x => diffCost (1/2) ρ (occ π f x) (occ τ f x)) μ :=
    diffCost_integrable (occ_integrable hπ) (occ_integrable hτ)
      (occ_mem_all hfI) (occ_mem_all hfI)
  calc
    _ = γ * α.real univ * ((∫ y, v y ∂π) - ∫ y, v y ∂τ) := by
      dsimp only [π, τ]
      rw [normalized_eq, normalized_eq, ← hm]
      field_simp
    _ ≤ γ * α.real univ * (∫ x, diffCost (1/2) ρ (occ π f x) (occ τ f x) ∂μ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono (hcost.const_mul _) ((binary_entropy_int hf hf01 hfI).const_mul _) ?_
      intro x
      obtain ⟨S, hS, hcols⟩ := binary_column hf hf01 x
      change γ * α.real univ * diffCost (1/2) ρ (occ π f x) (occ τ f x) ≤
        C * Real.negMulLog (occ ν f x)
      have hπx : occ π f x = (α.real univ)⁻¹ * α.real S := by
        exact (normalized_eq (fun y => f y x) α).trans (congrArg _ (hcols α))
      have hτx : occ τ f x = (β.real univ)⁻¹ * β.real S := by
        exact (normalized_eq (fun y => f y x) β).trans (congrArg _ (hcols β))
      rw [hπx, hτx, ← hm, hcols ν, pair_rescale _ _ _ _ hpos hγ]
      exact hc S hS

/-- Specialization for the exponent-six height kernel. -/
theorem pair_bound (hf : Measurable (uncurry f))
    (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hvα : Integrable v α) (hvβ : Integrable v β)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (hm : α.real univ = β.real univ)
    (hc : ∀ S : Set Y, MeasurableSet S →
      let A := 5/6 * α.real S
      let B := 5/6 * β.real S
      let M := 5/6 * α.real univ
      (1/2 : ℝ)*A*(1-B/M) + ρ*B*(1-A/M) ≤ 0.78*Real.negMulLog (ν.real S)) :
    5/6 * ((∫ y, v y ∂α) - ∫ y, v y ∂β) ≤
      0.78 * (∫ x, Real.negMulLog (∫ y, f y x ∂ν) ∂μ) := by
  exact pair_bound_weighted (γ := 5/6) (C := 0.78) (by norm_num) (by norm_num)
    hf hf01 hvα hvβ hgeo hm hc

end JointEntropy
