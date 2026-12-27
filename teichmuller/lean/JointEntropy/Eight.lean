import JointEntropy.Joint
import JointEntropy.Scale

/-! Full proportions and the adjustable coefficient from eight.md §1. -/
noncomputable section
namespace JointEntropy
open MeasureTheory Set Function

/-- All proportions, with the p ≤ 6.70 estimate actually supplied.
The caller may use any directed row potential, not just prefix distance. -/
theorem eight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {f : Y → X → ℝ} {b ρ p t : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hp : p ∈ Ioc (1:ℝ) 6.70) (hρ : ρ ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Icc 0 (cap ρ b))
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    t*(∫ y, v y ∂δ) + (1-ρ*t)/0.89 * rawT2 b p δ v ≤ entropy μ (occ δ f) := by
  obtain ⟨hpbad, hi, _, _⟩ := bad_data hm hv hv0 hb.1 he
  exact joint_of_second hb he hρ.1 ht (by norm_num) hf hf01 hm hv hv0 hgeo
    (second_bound_eight hb.1 hp (Ioc_subset_Icc_self hρ) hf hf01 hm hi hv0 hgeo)

/-- eight §1 (3), isolating the choice of t and the use of corrected entropy.
N may also be smaller than L - C h₂. -/
theorem eight_reserve {b ρ L C h₂ N V T E E' : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ) (hL : 0 < L) (hC : 0 < C)
    (hN : N ∈ Icc 0 (L-C*h₂)) (hT : 0 ≤ T) (hE : E ≤ E')
    (hjoint : ∀ t ∈ Icc 0 (cap ρ b), t*V + (1-ρ*t)/C*T ≤ E) :
    min (L*cap ρ b) (1/ρ*N) * V ≤ L*E' - h₂*T := by
  let t := min (cap ρ b) (1/ρ*N/L)
  have ht : t ∈ Icc 0 (cap ρ b) := by
    refine ⟨le_min ?_ (div_nonneg (mul_nonneg (by positivity) hN.1) hL.le), min_le_left _ _⟩
    exact le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  have hc : L*t ≤ 1/ρ*N := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  rw [one_div, le_inv_mul_iff₀ hρ] at hc
  have hh : h₂ ≤ L*((1-ρ*t)/C) := by
    rw [← mul_div_assoc, le_div_iff₀ hC]
    linarith only [hc, hN.2]
  have heq : min (L*cap ρ b) (1/ρ*N) = L*t := by
    unfold t
    rw [mul_min_of_nonneg _ _ hL.le, mul_div_cancel₀ _ hL.ne']
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left ((hjoint t ht).trans hE) hL.le,
    mul_le_mul_of_nonneg_right hh hT]

end JointEntropy
