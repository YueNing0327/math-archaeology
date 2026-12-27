import JointEntropy.SeptDirect
import JointEntropy.SeptSmallChordFee
import JointEntropy.IntervalShortReal

/-! Direct matching in seven dimensions. The row potential includes the
price change only on the retained interval. The constant D·b is assigned
only to positive heights, including when the bad set has measure zero. -/
open MeasureTheory Set
namespace JointEntropy.Sept
variable {p z b R q : ℝ}

/-- The first height coefficient is a secant at exponent γ ∈ (0,1).
Bernoulli's inequality suffices even if no row needs a positive charge. -/
theorem h_mem (hp : 1 < p) (hz : 0 < z) : h p z ∈ Icc (0:ℝ) 1 := by
  have hγ : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have hγ' : midShortGamma p ≤ 1 :=
    sub_le_self _ (div_nonneg zero_le_one (zero_lt_one.trans hp).le)
  have hZ := Real.rpow_pos_of_pos hz p
  refine ⟨?_, ?_⟩
  · rw [h, (mid_coefficients_eq hp hz).1]
    exact (mid_physical_signs hp hz).1
  apply (Cert.short_h_upper hp hz hZ le_rfl (le_refl (midShortGamma p))).trans
  rw [div_le_one (mul_pos hZ hγ)]
  linarith only [rpow_one_add_le_one_add_mul_self
    (neg_one_lt_zero.le.trans hZ.le) hγ.le hγ']

/-- Exact change of vertical label, not a second compression step. The
multiplicative corrected-section identity is valid also at l = 0. -/
theorem direct_identity {A : Set ℝ} (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R)
    (hq : admissible q) (p z b : ℝ) :
    let l := volume.real A
    let v := height (1/6) A
    let ξ := verticalCost A
    rowCost p z b l v =
      (1-h p z)*(1-l*Low.removedCost (tariff hq) A) -
      h p z*(fee ξ l v + 1.776*firstHeight A*prefixGap l v) +
      (s p z+(1-h p z)*cap (1/A₀) b)*v := by
  intro l v ξ
  have hv : l*ξ = -l*Real.log l+2*Real.log 2*v := corrected_section A
  have hf : ξ - -Real.log (l-v) = prefixGap l v := by
    have hgap := (Low.delete_gap hR hs).2
    rw [(first_length hR hs).2.2] at hgap
    exact hgap
  have hu : -Real.log l+2*Real.log 2*(v/l) = ξ := by
    rw [← mul_div_assoc, add_comm, ← sub_eq_add_neg]
    exact (verticalCost_eq A).symm
  unfold rowCost
  dsimp only
  rw [hu, show Real.log (1-v/l)+2*Real.log 2*(v/l) = prefixGap l v from rfl,
    ← hf, show firstHeight A = l-v from rfl, Low.removedCost,
    show (tariff hq).F = 1.776 from rfl, show verticalCost A = ξ from rfl,
    psi, psi, fee, premium]
  linarith only [hv]

private theorem direct_zero {l : ℝ} (hl : 0 ≤ l) (ha : 0 ≤ 1-h p z) :
    0 ≤ rowCost p z b l 0 := by
  have hf : moveFee l 0 = 0 := by
    rcases hl.eq_or_lt with he | he
    · simp [← he, moveFee]
    exact chord_fee_zero he
  have he : rowCost p z b l 0 = (1-h p z)*cutPsi 1.776 l := by
    simp [rowCost, cutPsi, hf]
    ring
  rw [he]
  exact mul_nonneg ha (cutPsi_nonneg (by norm_num) hl)

private theorem paid_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {v l cost : ℝ → ℝ} (ha : 0 ≤ 1-h p z) (hv : Measurable v)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (he : ν.real {y | 0 < v y} = b) (hi : Integrable cost ν)
    (heq : ∀ y, rowCost p z b (l y) (v y) = cost y)
    (hpaid : ∀ l v : ℝ, 0 < b → 0 < l → v ∈ Icc 0 (l/2) → 0 ≤ D p z*b+rowCost p z b l v) :
    0 ≤ D p z*b^2 + ∫ y, cost y ∂ν := by
  let E := {y | 0 < v y}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hv
  have hc : Integrable (E.indicator (fun _ => D p z*b)) ν :=
    (integrable_const _).indicator hE
  have hpos : ∀ᵐ y ∂ν, y ∈ E → 0 < b := by
    by_cases hb : 0 < b
    · exact .of_forall fun _ _ => hb
    have hz : ν.real E = 0 := le_antisymm (he.le.trans (not_lt.mp hb)) measureReal_nonneg
    have hn : ∀ᵐ y ∂ν, y ∉ E := ae_iff.mpr (by
      simpa using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)
    exact hn.mono fun _ hy he => (hy he).elim
  have hpoint : ∀ᵐ y ∂ν, 0 ≤ E.indicator (fun _ => D p z*b) y + cost y := by
    filter_upwards [hpos] with y hy
    rw [← heq]
    by_cases hm : y ∈ E
    · rw [indicator_of_mem hm]
      have hl : 0 < l y := by linarith only [show 0 < v y from hm, (hvl y).2]
      exact hpaid _ _ (hy hm) hl (hvl y)
    · have hz' : v y = 0 := le_antisymm (not_lt.mp hm) (hvl y).1
      have hl : 0 ≤ l y := by linarith only [(hvl y).1, (hvl y).2]
      rw [indicator_of_notMem hm, zero_add, hz']
      exact direct_zero hl ha
  have ht := integral_nonneg_of_ae hpoint
  rw [integral_add hc hi, integral_indicator hE, setIntegral_const,
    smul_eq_mul, show ν.real E = b from he] at ht
  linarith only [ht]

theorem row_budget {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hq : admissible q) (ha : 0 ≤ 1-h p z)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b)
    (hpaid : ∀ l v : ℝ, 0 < b → 0 < l → v ∈ Icc 0 (l/2) → 0 ≤ D p z*b+rowCost p z b l v) :
    let v := fun y => height (1/6) (I y)
    let l := fun y => volume.real (I y)
    let orig := fun y => 1-l y*Low.removedCost (tariff hq) (I y)
    let bill := fun y => fee (verticalCost (I y)) (l y) (v y) +
      1.776*firstHeight (I y)*prefixGap (l y) (v y)
    0 ≤ D p z*b^2 + (1-h p z)*(∫ y in U, orig y) -
      h p z*(∫ y in U, bill y) + (s p z+(1-h p z)*cap (1/A₀) b)*(∫ y in U, v y) := by
  intro v l orig bill
  have hu : volume U ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  obtain ⟨_, hm, _, hv, _, hvl⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  let t := s p z+(1-h p z)*cap (1/A₀) b
  let cost := fun y => (1-h p z)*orig y - h p z*bill y + t*v y
  have ho : Integrable orig (volume.restrict U) :=
    Pairing.finite_labels hu hI hf (fun A => 1-volume.real A*Low.removedCost (tariff hq) A)
  have hd : Integrable bill (volume.restrict U) :=
    Pairing.finite_labels hu hI hf (fun A =>
      fee (verticalCost A) (volume.real A) (height (1/6) A) +
      1.776*firstHeight A*prefixGap (volume.real A) (height (1/6) A))
  have hi₁ : Integrable (fun y => (1-h p z)*orig y - h p z*bill y) (volume.restrict U) :=
    (ho.const_mul _).sub (hd.const_mul _)
  have hi : Integrable cost (volume.restrict U) := hi₁.add (hv.const_mul _)
  have ht := paid_integral ha hm hvl he hi (fun y => direct_identity hR (hs y) hq p z b) hpaid
  unfold cost at ht
  rw [integral_add hi₁ (hv.const_mul _), integral_sub (ho.const_mul _) (hd.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at ht
  unfold t at ht
  linarith only [ht]

end JointEntropy.Sept
