import JointEntropy.Column
import JointEntropy.Overlap

/-! Integration on the column axis, then averaging over the two row laws. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {η : Measure Z} [IsProbabilityMeasure η]

def entropy (μ : Measure X) (u : X → ℝ) := ∫ x, H (u x) ∂μ

theorem integrable_entropy {u : X → ℝ} (hu : Integrable u μ)
    (hu' : ∀ x, u x ∈ Icc (0:ℝ) 1) : Integrable (fun x => H (u x)) μ := by
  refine Integrable.of_bound (continuous_H.comp_aestronglyMeasurable hu.aestronglyMeasurable) 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg (hu' x))]
  exact (H_le (hu' x).1).trans (sub_le_self _ (hu' x).1)

theorem binary_mem {a : ℝ} (ha : a = 0 ∨ a = 1) : a ∈ Icc (0:ℝ) 1 := by
  rcases ha with rfl | rfl <;> simp

theorem binary_integrable {a : X → ℝ} (ha : Measurable a) (h : ∀ x, a x = 0 ∨ a x = 1) :
    Integrable a μ := by
  refine Integrable.of_bound ha.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rcases h x with h | h <;> simp [h]

variable {b ρ t T C : ℝ}

theorem integrate_column {u g : X → ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hu : Integrable u μ) (hg : Integrable g μ)
    (hu' : ∀ x, u x ∈ Icc (0:ℝ) 1) (hg' : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (htb : t ≤ -2*Real.log b) (htρ : ρ*t ≤ 1-b) :
    b*t * (∫ x, diffCost (1/2) ρ (u x) (g x) ∂μ) + (1-ρ*t)*b * entropy μ u ≤
      entropy μ (fun x => (1-b)*g x + b*u x) := by
  have hi := (diffCost_integrable (a := 1/2) (d := ρ) hu hg hu' hg').const_mul (b*t)
  have hj := (integrable_entropy hu hu').const_mul ((1-ρ*t)*b)
  have hβ := (hg.const_mul (1-b)).add (hu.const_mul b)
  have hm : ∀ x, (1-b)*g x + b*u x ∈ Icc (0:ℝ) 1 := by
    intro x
    have ha := sub_nonneg.mpr hb.2
    constructor
    · exact add_nonneg (mul_nonneg ha (hg' x).1) (mul_nonneg hb.1 (hu' x).1)
    · linarith only [mul_le_mul_of_nonneg_left (hg' x).2 ha, mul_le_mul_of_nonneg_left (hu' x).2 hb.1]
  unfold entropy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  refine integral_mono (hi.add hj) (integrable_entropy hβ hm) fun x => ?_
  dsimp [diffCost]
  linarith only [column hb (hu' x) (hg' x) hρ ht htb htρ]

/-- From the pointwise test against a good row and a separate bound for
the bad-row layer, obtain the full allocation. No averaging is assumed. -/
theorem allocation {f : Y → X → ℝ} {g : Z → X → ℝ} {v : Y → ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (htb : t ≤ -2*Real.log b) (htρ : ρ*t ≤ 1-b) (hC : 0 < C)
    (hf : Integrable (uncurry f) (ν.prod μ)) (hg : Integrable (uncurry g) (η.prod μ))
    (hf' : ∀ y x, f y x ∈ Icc (0:ℝ) 1) (hg' : ∀ z x, g z x ∈ Icc (0:ℝ) 1)
    (hv : Integrable v ν)
    (htest : ∀ᵐ y ∂ν, ∀ᵐ z ∂η, v y ≤
      ∫ x, (f y x * (1 - g z x) / 2 + ρ * g z x * (1 - f y x)) ∂μ)
    (hT : T / b ≤ C * entropy μ (occ ν f)) :
    t * (b * ∫ y, v y ∂ν) + (1-ρ*t)/C * T ≤
      entropy μ (fun x => (1-b)*occ η g x + b*occ ν f x) := by
  have ho := overlap hf hg hf' hg' hv htest
  have he (u s : ℝ) : (1-s)*u/2 + ρ*s*(1-u) = diffCost (1/2) ρ u s := by
    unfold diffCost
    ring
  simp_rw [he] at ho
  have hi := integrate_column (Ioc_subset_Icc_self hb) (occ_integrable hf) (occ_integrable hg)
    (occ_mem_all hf') (occ_mem_all hg') hρ ht htb htρ
  rw [div_le_iff₀ hb.1] at hT
  have hk : 0 ≤ 1-ρ*t := by linarith only [htρ, hb.1]
  have hpaid : (1-ρ*t)/C * T ≤ (1-ρ*t)*b * entropy μ (occ ν f) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith only [mul_le_mul_of_nonneg_left hT hk]
  linarith only [hi, hpaid, mul_le_mul_of_nonneg_left ho (mul_nonneg hb.1.le ht)]

end JointEntropy
