import JointEntropy.HexLargeRowsConvex
import JointEntropy.HexLargeGood
import JointEntropy.HexLargeHalf

/-! six-large.md §3. Integrate the two genuinely different row classes
separately; their g credits cancel because the bad class has mass b. -/
open Set MeasureTheory
namespace JointEntropy.Hex

variable {b h D s J e g md mg l v : ℝ}

theorem bad_row (hc : RowCheck b h D s J e g md mg) (hl : 0 < l)
    (hv : v ∈ Ioc (0:ℝ) (l/2)) :
    0 ≤ D*b+(1-b)*g+rowNet b h s J e md mg l v := by
  have hp : 0 < l/2 := by positivity
  let w := v/(l/2)
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hv.1.le hp.le, (div_le_one hp).mpr hv.2⟩
  have hw' := sub_nonneg.mpr hw.2
  have chord := (badNet_concave hc hl.le).2 (left_mem_Icc.mpr hp.le)
    (right_mem_Icc.mpr hp.le) hw' hw.1 (sub_add_cancel 1 w)
  simp only [smul_eq_mul, mul_zero, zero_add, show w*(l/2) = v from div_mul_cancel₀ _ hp.ne'] at chord
  have he : rowNet b h s J e md mg l v = badNet b h s J e md mg l v := by
    simp only [rowNet, original, ite_eq_left hv.1, badNet]
  rw [he]
  linarith only [chord, mul_nonneg hw' (bad_zero hc hl.le), mul_nonneg hw.1 (bad_half hc hl)]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Finite-range rows allow arbitrary real-valued charges, without
requiring continuity across the split at v=0. -/
theorem row_integrable {l v : Y → ℝ}
    (hl : Measurable l) (hv : Measurable v) (hfl : (range l).Finite) (hfv : (range v).Finite)
    (F : ℝ → ℝ → ℝ) : Integrable (fun y => F (l y) (v y)) ν := by
  let A := range l ×ˢ range v
  let f : Y → A := fun y => ⟨(l y,v y), ⟨mem_range_self y,mem_range_self y⟩⟩
  have hf : Measurable f := (hl.prodMk hv).subtype_mk
  have : Finite A := (hfl.prod hfv).to_subtype
  let G : A → ℝ := fun z => F z.val.1 z.val.2
  have hG := (measurable_of_countable G).comp hf
  obtain ⟨C,hC⟩ := (finite_range (fun z : A => ‖G z‖)).bddAbove
  exact Integrable.of_bound hG.aestronglyMeasurable C
    (.of_forall fun y => hC (mem_range_self (f y)))

/-- The integrated row budget is valid more generally whenever the
four terms are integrable. No division by the good mass 1-b is used. -/
theorem budget_rows_of_integrable {l v : Y → ℝ}
    (hc : RowCheck b h D s J e g md mg) (hv : Measurable v)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2)) (hbad : ν.real {y | 0 < v y} = b)
    (hl : Integrable l ν) (hi : Integrable v ν)
    (hO : Integrable (fun y => original b md mg (l y) (v y)) ν)
    (hR : Integrable (fun y => retained (l y-v y)) ν) :
    let B := {y | 0 < v y}
    0 ≤ D*b^2 + (∫ y, original b md mg (l y) (v y) ∂ν)
      - h*(∫ y, retained (l y-v y) ∂ν) + (s+J)*(∫ y, v y ∂ν)
      + b*e*(∫ y in Bᶜ, l y ∂ν) - e*(1-b)*(∫ y in B, l y - 2*v y ∂ν) := by
  intro B
  have hB : MeasurableSet B := measurableSet_lt measurable_const hv
  have hG : ν.real Bᶜ = 1-b := by
    rw [probReal_compl_eq_one_sub hB, show ν.real B = b from hbad]
  let cost := fun y => original b md mg (l y) (v y) - h*retained (l y-v y) + (s+J)*v y
  have hC : Integrable cost ν := (hO.sub (hR.const_mul h)).add (hi.const_mul (s+J))
  have hgood : (1-b)*(b*g) ≤ (∫ y in Bᶜ, cost y ∂ν) + b*e*(∫ y in Bᶜ, l y ∂ν) := by
    have hs : (∫ _ in Bᶜ, b*g ∂ν) ≤ ∫ y in Bᶜ, cost y + b*e*l y ∂ν := by
      refine setIntegral_mono_on (integrable_const _) (hC.add (hl.const_mul _)).integrableOn
        hB.compl ?_
      intro y hy
      have hvy : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
      change b*g ≤ cost y + b*e*l y
      simp only [cost, hvy, sub_zero, mul_zero, add_zero]
      exact good_row hc (by linarith only [(hvl y).1, (hvl y).2])
    rw [setIntegral_const, smul_eq_mul, hG, integral_add hC.restrict
      ((hl.const_mul _).restrict), integral_const_mul] at hs
    exact hs
  have hrest : b*(-(D*b+(1-b)*g)) ≤ (∫ y in B, cost y ∂ν) -
      e*(1-b)*(∫ y in B, l y - 2*v y ∂ν) := by
    have ht : Integrable (fun y => l y - 2*v y) ν := hl.sub (hi.const_mul 2)
    have hs : (∫ _ in B, -(D*b+(1-b)*g) ∂ν) ≤
        ∫ y in B, cost y - e*(1-b)*(l y-2*v y) ∂ν := by
      refine setIntegral_mono_on (integrable_const _) (hC.sub (ht.const_mul _)).integrableOn hB ?_
      intro y hy
      have hvy : 0 < v y := hy
      have hly : 0 < l y := by linarith only [hvy, (hvl y).2]
      refine neg_le_iff_add_nonneg.mpr ?_
      rw [add_comm]
      exact bad_row hc hly ⟨hvy,(hvl y).2⟩
    rw [setIntegral_const, smul_eq_mul, show ν.real B = b from hbad,
      integral_sub hC.restrict (ht.const_mul _).restrict, integral_const_mul] at hs
    exact hs
  have htotal : (∫ y in B, cost y ∂ν) + ∫ y in Bᶜ, cost y ∂ν =
      (∫ y, original b md mg (l y) (v y) ∂ν) - h*(∫ y, retained (l y-v y) ∂ν) +
      (s+J)*(∫ y, v y ∂ν) := by
    rw [integral_add_compl hB hC]
    unfold cost
    have hOR : Integrable (fun y => original b md mg (l y) (v y) - h*retained (l y-v y)) ν :=
      hO.sub (hR.const_mul h)
    rw [integral_add hOR (hi.const_mul _), integral_sub hO
      (hR.const_mul h), integral_const_mul, integral_const_mul]
  linarith only [hgood, hrest, htotal]

theorem budget_rows {l v : Y → ℝ}
    (hc : RowCheck b h D s J e g md mg)
    (hl : Measurable l) (hv : Measurable v) (hfl : (range l).Finite) (hfv : (range v).Finite)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2)) (hbad : ν.real {y | 0 < v y} = b) :
    let B := {y | 0 < v y}
    0 ≤ D*b^2 + (∫ y, original b md mg (l y) (v y) ∂ν)
      - h*(∫ y, retained (l y-v y) ∂ν) + (s+J)*(∫ y, v y ∂ν)
      + b*e*(∫ y in Bᶜ, l y ∂ν) - e*(1-b)*(∫ y in B, l y - 2*v y ∂ν) := by
  have hi := row_integrable (ν := ν) hl hv hfl hfv
  exact budget_rows_of_integrable hc hv hvl hbad (hi fun x _ => x) (hi fun _ y => y)
    (hi (original b md mg)) (hi fun x y => retained (x-y))

end JointEntropy.Hex
