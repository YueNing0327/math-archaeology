import JointEntropy.MidDeleteRow
import JointEntropy.MidTallRows
import JointEntropy.MidFrozen
import JointEntropy.MidDeleteData

/-! Consumption of the scalar short-height budget. The bad rows receive
one share D*b each, while the good rows use no constant share. The row
measure is not rescaled in any of the three final integrals. -/
noncomputable section
namespace JointEntropy
open Set MeasureTheory

/-- Pointwise rearrangement of the two vertical bills. The identity
also holds for a null row, without canceling its length. -/
theorem mid_delete_identity {A : Set ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R) (h R₀ : ℝ) :
    let l := volume.real A
    let v := height 0.173 A
    deleteRow 0.377 h R₀ l v =
      (1-h)*(1-l*removedCost A) - h*deleteBill A + R₀*v := by
  intro l v
  have hv : l * midVerticalCost A = -l * Real.log l + 2 * Real.log 2 * v :=
    corrected_section_at (by norm_num : (0.173:ℝ) ∈ Icc (1/6:ℝ) 0.173) A
  have hf : midVerticalCost A - -Real.log (l-v) = prefixGap l v := by
    have hgap := (mid_gap hR hs).2
    rw [(mid_first_length hR hs).2.2] at hgap
    exact hgap
  have hu : 2*Real.log 2*v/l - Real.log l = midVerticalCost A := (mid_verticalCost_eq A).symm
  rw [deleteRow, hu, show 1 + (0.377:ℝ) = 1.377 by norm_num]
  change psi l - h*psi (l-v) - ((1-h)*l+h*v)*positivePrice 1.377 (midVerticalCost A) -
    0.377*h*(l-v)*prefixGap l v + (R₀-2*Real.log 2)*v =
    (1-h)*(1-l*removedCost A) - h*(v*removedCost A+(l-v)*(1.377*prefixGap l v)) + R₀*v
  rw [← hf, removedCost, psi, psi]
  linarith only [hv]

/-- Integrate the chord estimate and give a share only to positive-height
rows. The conclusion is independent of any conditional row law. -/
theorem mid_delete_rows {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {v l cost : Y → ℝ} {M h R₀ D b : ℝ}
    (hm : 0 ≤ M) (hcurve : 4*Real.log 2*M ≤ 1+M) (hh : 0 ≤ h) (ha : 0 < 1-h)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hR₀ : 0 ≤ R₀)
    (hd : demand (1+M) (1-h) (D*b) ≤ R₀)
    (hv : Measurable v) (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (he : ν.real {y | 0 < v y} = b) (hi : Integrable cost ν)
    (heq : ∀ y, deleteRow M h R₀ (l y) (v y) = cost y) :
    0 ≤ D*b^2 + ∫ y, cost y ∂ν := by
  let B := {y | 0 < v y}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hv
  have hconstant : Integrable (B.indicator (fun _ => D*b)) ν :=
    (integrable_const _).indicator hB
  have hpoint (y : Y) : 0 ≤ B.indicator (fun _ => D*b) y + cost y := by
    rw [← heq]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hl : 0 < l y := by linarith only [show 0 < v y from hy, (hvl y).2]
      exact delete_bad_row hm hcurve hh ha (mul_nonneg hD hb) hl (hvl y) hR₀ hd
    · have hz : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
      have hl : 0 ≤ l y := by linarith only [(hvl y).1, (hvl y).2]
      rw [indicator_of_notMem hy, zero_add, hz]
      exact delete_good_row hm ha hl
  have hsum := integral_nonneg (μ := ν) hpoint
  rw [integral_add hconstant hi, integral_indicator hB, setIntegral_const,
    smul_eq_mul, show ν.real B = b from he] at hsum
  linarith only [hsum]

variable {U : Set ℝ} {I : ℝ → Set ℝ} {p z b R : ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem mid_delete_budget
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : 1 < p) (hz : 0 < z)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b)
    (hb : b ∈ Ioc (0:ℝ) 1) (hc : MidShortBudget 0.377 1.45 p z b) :
    let v := fun y => height 0.173 (I y)
    let h := midShortH p z
    let R₀ := midShortS p z-midShortJ p z 0.377 1.45+(1-h)*cap (rate 0.173) b
    let orig := fun y => 1-volume.real (I y)*removedCost (I y)
    0 ≤ midShortD p z*b^2 + (1-h)*(∫ y in U, orig y) -
      h*(∫ y in U, deleteBill (I y)) + R₀*(∫ y in U, v y) := by
  intro v h R₀ orig
  obtain ⟨_, hm, _, hv, _, hvl⟩ := mid_row_geometry (δ := volume.restrict U) hR hs hI
  obtain ⟨_, _, hW, _, _, hbill⟩ := mid_delete_data (U := U) hR hs hI
  have ho : Integrable orig (volume.restrict U) := (integrable_const (1:ℝ)).sub hW
  obtain ⟨ha, hbudget⟩ := hc
  obtain ⟨hr, hd⟩ := max_le_iff.mp hbudget
  have hR₀ : 0 ≤ R₀ := add_nonneg hr (mul_nonneg ha.le (mid_cap_nonneg hb))
  have hh : 0 ≤ h := by
    rw [show h = MidTall.h p z from (mid_coefficients_eq hp hz).1]
    exact (mid_physical_signs hp hz).1
  have hD : 0 ≤ midShortD p z := by
    rw [(mid_coefficients_eq hp hz).2.2.1]
    exact (mid_physical_signs hp hz).2.2.le
  have hcurve : 4*Real.log 2*0.377 ≤ 1+(0.377:ℝ) := by linarith only [Real.log_two_lt_d9]
  have hd' : demand (1+0.377) (1-h) (midShortD p z*b) ≤ R₀ :=
    sub_le_iff_le_add.mp hd
  let cost := fun y => (1-h)*orig y - h*deleteBill (I y) + R₀*v y
  have hi₁ : Integrable (fun y => (1-h)*orig y - h*deleteBill (I y)) (volume.restrict U) :=
    (ho.const_mul _).sub (hbill.const_mul _)
  have hi₂ : Integrable (fun y => R₀*v y) (volume.restrict U) := hv.const_mul _
  have hi : Integrable cost (volume.restrict U) := hi₁.add hi₂
  have ht := mid_delete_rows (by norm_num) hcurve hh ha hD hb.1.le hR₀ hd'
    hm hvl he hi (fun y => mid_delete_identity hR (hs y) h R₀)
  unfold cost at ht
  rw [integral_add hi₁ hi₂, integral_sub (ho.const_mul (1-h)) (hbill.const_mul h),
    integral_const_mul, integral_const_mul, integral_const_mul] at ht
  linarith only [ht]

end JointEntropy
