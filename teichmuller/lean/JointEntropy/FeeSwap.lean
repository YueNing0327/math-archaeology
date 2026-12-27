import JointEntropy.FeeDefs
import JointEntropy.FirstHeight

/-! First-layer displacement comparison. Fubini is applied separately to
the two directed differences, on the same pair of measurable diagrams. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

variable {I J : ℝ → Set ℝ} {R S : ℝ}

/-- One directed difference, counting exactly the same points in either order. -/
private theorem gap_fubini (hsI : ∀ y, I y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    Integrable (fun y => volume.real (I y \ J y)) volume ∧
    Integrable (fun x => volume.real (slice I x \ slice J x)) volume ∧
    (∫ y, volume.real (I y \ J y)) = ∫ x, volume.real (slice I x \ slice J x) := by
  classical
  let G := {z : ℝ × ℝ | z.2 ∈ I z.1 \ J z.1}
  have hG : MeasurableSet G := hI.diff hJ
  have hsub : G ⊆ Ioo 0 S ×ˢ Ioo 0 R := by
    intro z hz
    refine ⟨?_, hsI z.1 hz.1⟩
    by_contra h
    have hin := hz.1
    rw [heI _ h] at hin
    exact hin
  have hi : Integrable (rowIndicator G) (volume.prod volume) := by
    refine rowIndicator_integrable hG (measure_ne_top_of_subset hsub ?_)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have hrow (y : ℝ) : volume.real (I y \ J y) = ∫ x, rowIndicator G (y,x) := by
    have hm : MeasurableSet (I y \ J y) := measurable_prodMk_left hG
    have he : (fun x => rowIndicator G (y,x)) = rowIndicator (I y \ J y) := by
      funext x
      simp only [G, rowIndicator, indicator_apply, mem_ofPred_eq]
    rw [he, rowIndicator, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have hcol (x : ℝ) : volume.real (slice I x \ slice J x) = ∫ y, rowIndicator G (y,x) := by
    have hm : MeasurableSet (slice I x \ slice J x) := measurable_prodMk_right hG
    have he : (fun y => rowIndicator G (y,x)) = rowIndicator (slice I x \ slice J x) := by
      funext y
      simp only [G, slice, rowIndicator, indicator_apply, mem_ofPred_eq, mem_sdiff]
    rw [he, rowIndicator, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hrow, hcol]
  exact ⟨hi.integral_prod_left, hi.integral_prod_right,
    (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)⟩

theorem fee_integrable (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    Integrable (fun y => pairFee (I y) (J y)) volume :=
  ((gap_fubini hsI heI hI hJ).1.const_mul _).add
    ((gap_fubini hsJ heJ hJ hI).1.const_mul _)

theorem fee_slice_integrable (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    Integrable (fun x => pairFee (slice I x) (slice J x)) volume :=
  ((gap_fubini hsI heI hI hJ).2.1.const_mul _).add
    ((gap_fubini hsJ heJ hJ hI).2.1.const_mul _)

theorem fee_swap (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    (∫ y, pairFee (I y) (J y)) = ∫ x, pairFee (slice I x) (slice J x) := by
  obtain ⟨hr₁, hc₁, he₁⟩ := gap_fubini hsI heI hI hJ
  obtain ⟨hr₂, hc₂, he₂⟩ := gap_fubini hsJ heJ hJ hI
  unfold pairFee
  rw [integral_add (hr₁.const_mul _) (hr₂.const_mul _),
    integral_add (hc₁.const_mul _) (hc₂.const_mul _)]
  simp only [integral_const_mul, he₁, he₂]

private theorem first_difference {A B : Set ℝ} (hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume.real (Ioo 0 (firstHeight A) \ Ioo 0 (firstHeight B)) ≤
      (9/8 : ℝ) * volume.real (A \ B) := by
  rcases le_total (firstHeight A) (firstHeight B) with h | h
  · rw [sdiff_eq_empty.mpr (Ioo_subset_Ioo_right h), measureReal_empty]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  · rw [measureReal_sdiff (Ioo_subset_Ioo_right h) measurableSet_Ioo measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero, sub_zero,
      max_eq_left (firstHeight_mem hR ha).1, max_eq_left (firstHeight_mem hR hb).1]
    exact firstHeight_sub hR ha hb hA hB

/-- The 9/8 bound holds in each direction, before either cost is weighted. -/
theorem first_pairFee_le {A B : Set ℝ} (hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairFee (Ioo 0 (firstHeight A)) (Ioo 0 (firstHeight B)) ≤ (9/8:ℝ) * pairFee A B := by
  unfold pairFee
  refine (add_le_add (mul_le_mul_of_nonneg_left (first_difference hR ha hb hA hB)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    (mul_le_mul_of_nonneg_left (first_difference hR hb ha hB hA)
      (by norm_num : (0:ℝ) ≤ 1/6))).trans_eq ?_
  ring

private theorem first_inside (hR : 0 ≤ R) (hsI : ∀ y, I y ⊆ Ioo 0 R) :
    ∀ y, firstRows I y ⊆ Ioo 0 R :=
  fun y => Ioo_subset_Ioo_right (firstHeight_mem hR (hsI y)).2

private theorem first_outside (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) :
    ∀ y, y ∉ Ioo 0 S → firstRows I y = ∅ :=
  fun y hy => by simp [firstRows, heI y hy]

/-- Compare the costs on columns by switching to rows, applying the directed
height estimate, and switching back. -/
theorem fee_swap_le (hR : 0 ≤ R)
    (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    (∫ x, pairFee (slice (firstRows I) x) (slice (firstRows J) x)) ≤
      (9/8:ℝ) * ∫ x, pairFee (slice I x) (slice J x) := by
  have hI' := firstRows_graph hR hsI hI
  have hJ' := firstRows_graph hR hsJ hJ
  have hsI' := first_inside hR hsI
  have hsJ' := first_inside hR hsJ
  have heI' := first_outside heI
  have heJ' := first_outside heJ
  rw [← fee_swap hsI' hsJ' heI' heJ' hI' hJ', ← fee_swap hsI hsJ heI heJ hI hJ,
    ← integral_const_mul]
  refine integral_mono (fee_integrable hsI' hsJ' heI' heJ' hI' hJ')
    ((fee_integrable hsI hsJ heI heJ hI hJ).const_mul _) fun y => ?_
  exact first_pairFee_le hR (hsI y) (hsJ y) (measurable_prodMk_left hI) (measurable_prodMk_left hJ)

end JointEntropy

