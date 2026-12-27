import JointEntropy.NineTag
import JointEntropy.NineBudget
import JointEntropy.LowDeleteData
import JointEntropy.PairFinish

/-! Small-height ledger in nine-small.md §1. Only positive-displacement
rows receive the constant D*b. The charge for displacement is capped
pointwise, before integration. -/
namespace JointEntropy.Nine
open MeasureTheory Set

variable {R q p z b : ℝ}

/-- Rearrangement of the vertical charges at the original price 1/6.
This identity includes null rows. -/
theorem delete_identity {A : Set ℝ} (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R)
    (hq : admissible q) (h R₀ : ℝ) :
    let l := volume.real A
    let v := height (1/6) A
    deleteRow 0.506 h R₀ l v =
      (1-h)*(1-l*Low.removedCost (tariff hq) A) - h*Low.deleteBill (tariff hq) A + R₀*v := by
  intro l v
  have hv : l * verticalCost A = -l * Real.log l + 2*Real.log 2*v := corrected_section A
  have hf : verticalCost A - -Real.log (l-v) = prefixGap l v := by
    have hgap := (Low.delete_gap hR hs).2
    rw [(first_length hR hs).2.2] at hgap
    exact hgap
  have hu : 2*Real.log 2*v/l - Real.log l = verticalCost A := (verticalCost_eq A).symm
  rw [deleteRow, hu, show 1+(0.506:ℝ) = 1.506 by norm_num]
  change psi l - h*psi (l-v) - ((1-h)*l+h*v)*positivePrice 1.506 (verticalCost A) -
    0.506*h*(l-v)*prefixGap l v + (R₀-2*Real.log 2)*v =
      (1-h)*(1-l*Low.removedCost (tariff hq) A) -
        h*(v*Low.removedCost (tariff hq) A+(l-v)*(1.506*prefixGap l v)) + R₀*v
  rw [← hf, Low.removedCost, show (tariff hq).F = 1.506 from rfl, psi, psi]
  linarith only [hv]

private theorem paid_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {v l cost : ℝ → ℝ}
    (hp : p ∈ Icc (6.409:ℝ) 6.410) (hz : z ∈ Ioc (0:ℝ) 2.3)
    (hb : b ∈ Ioc (0:ℝ) 1) (hv : Measurable v)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (he : ν.real {y | 0 < v y} = b) (hi : Integrable cost ν)
    (heq : ∀ y, rowCost p z b (l y) (v y) = cost y) :
    0 ≤ D p z*b^2 + ∫ y, cost y ∂ν := by
  let E := {y | 0 < v y}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hv
  have hc : Integrable (E.indicator (fun _ => D p z*b)) ν :=
    (integrable_const _).indicator hE
  have ha := ((budget hp z hz.1 b hb).1 hz.2).1
  have hpoint (y : ℝ) : 0 ≤ E.indicator (fun _ => D p z*b) y + cost y := by
    rw [← heq]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      have hl : 0 < l y := by linarith only [show 0 < v y from hy, (hvl y).2]
      exact row_paid hp hz hb hl (hvl y)
    · have hz' : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
      have hl : 0 ≤ l y := by linarith only [(hvl y).1, (hvl y).2]
      rw [indicator_of_notMem hy, zero_add, hz', rowCost, mul_zero, min_eq_right hl,
        mul_zero, sub_zero]
      exact delete_good_row (by norm_num) ha hl
  have ht := integral_nonneg (μ := ν) hpoint
  rw [integral_add hc hi, integral_indicator hE, setIntegral_const,
      smul_eq_mul, show ν.real E = b from he] at ht
  linarith only [ht]

variable {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem delete_budget
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hq : admissible q) (hp : p ∈ Icc (6.409:ℝ) 6.410) (hz : z ∈ Ioc (0:ℝ) 2.3)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b)
    (hb : b ∈ Ioc (0:ℝ) 1) :
    let P := tariff hq
    let v := fun y => height (1/6) (I y)
    let h := H₁ p z
    let R₀ := S p z-J p z+(1-h)*cap rho b
    let orig := fun y => 1-volume.real (I y)*Low.removedCost P (I y)
    0 ≤ D p z*b^2 + (1-h)*(∫ y in U, orig y) -
      h*(∫ y in U, Low.deleteBill P (I y)) + R₀*(∫ y in U, v y) -
      0.16*h*(∫ y in U, min (volume.real (I y)) (A₀*v y)) := by
  intro P v h R₀ orig
  have hu : volume U ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  obtain ⟨_, hm, _, hv, _, hvl⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  let bill := fun y => Low.deleteBill P (I y)
  let movement := fun y => min (volume.real (I y)) (A₀*v y)
  let cost := fun y => (1-h)*orig y - h*bill y + R₀*v y - 0.16*h*movement y
  have ho : Integrable orig (volume.restrict U) :=
    Pairing.finite_labels hu hI hf (fun A => 1-volume.real A*Low.removedCost P A)
  have hd : Integrable bill (volume.restrict U) :=
    Pairing.finite_labels hu hI hf (Low.deleteBill P)
  have hw : Integrable movement (volume.restrict U) :=
    Pairing.finite_labels hu hI hf (fun A => min (volume.real A) (A₀*height (1/6) A))
  have hi₁ : Integrable (fun y => (1-h)*orig y - h*bill y) (volume.restrict U) :=
    (ho.const_mul _).sub (hd.const_mul _)
  have hi₂ : Integrable (fun y => (1-h)*orig y - h*bill y + R₀*v y) (volume.restrict U) :=
    hi₁.add (hv.const_mul _)
  have hi : Integrable cost (volume.restrict U) := hi₂.sub (hw.const_mul _)
  have ht := paid_integral hp hz hb hm hvl he hi (fun y => by
    rw [rowCost, delete_identity hR (hs y) hq])
  unfold cost at ht
  rw [integral_sub hi₂ (hw.const_mul _), integral_add hi₁ (hv.const_mul _),
    integral_sub (ho.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at ht
  unfold bill movement at ht
  linarith only [ht]

end JointEntropy.Nine
