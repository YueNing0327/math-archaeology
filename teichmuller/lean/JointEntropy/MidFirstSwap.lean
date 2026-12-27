import JointEntropy.MidFirstHeight
import JointEntropy.CutCompare

/-! First-layer displacement comparison. Fubini is applied separately to
the two directed differences, on the same pair of measurable diagrams. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

variable {I J : ℝ → Set ℝ} {R S d : ℝ}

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

theorem feeAt_integrable (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    Integrable (fun y => pairFeeAt d (I y) (J y)) volume :=
  ((gap_fubini hsI heI hI hJ).1.const_mul _).add
    ((gap_fubini hsJ heJ hJ hI).1.const_mul _)

theorem feeAt_slice_integrable (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    Integrable (fun x => pairFeeAt d (slice I x) (slice J x)) volume :=
  ((gap_fubini hsI heI hI hJ).2.1.const_mul _).add
    ((gap_fubini hsJ heJ hJ hI).2.1.const_mul _)

theorem feeAt_swap (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    (∫ y, pairFeeAt d (I y) (J y)) = ∫ x, pairFeeAt d (slice I x) (slice J x) := by
  obtain ⟨hr₁, hc₁, he₁⟩ := gap_fubini hsI heI hI hJ
  obtain ⟨hr₂, hc₂, he₂⟩ := gap_fubini hsJ heJ hJ hI
  unfold pairFeeAt
  rw [integral_add (hr₁.const_mul _) (hr₂.const_mul _),
    integral_add (hc₁.const_mul _) (hc₂.const_mul _)]
  simp only [integral_const_mul, he₁, he₂]

private theorem first_difference {A B : Set ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume.real (Ioo 0 (firstHeightAt d A) \ Ioo 0 (firstHeightAt d B)) ≤
      (9/8 : ℝ) * volume.real (A \ B) := by
  rcases le_total (firstHeightAt d A) (firstHeightAt d B) with h | h
  · rw [sdiff_eq_empty.mpr (Ioo_subset_Ioo_right h), measureReal_empty]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  · rw [measureReal_sdiff (Ioo_subset_Ioo_right h) measurableSet_Ioo measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero, sub_zero,
      max_eq_left (firstHeightAt_mem hd hR ha).1, max_eq_left (firstHeightAt_mem hd hR hb).1]
    exact firstHeightAt_sub hd hR ha hb hA hB

/-- The 9/8 bound holds in each direction, before either cost is weighted. -/
theorem first_pairFeeAt_le {A B : Set ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairFeeAt d (Ioo 0 (firstHeightAt d A)) (Ioo 0 (firstHeightAt d B)) ≤ (9/8:ℝ) * pairFeeAt d A B := by
  unfold pairFeeAt
  refine (add_le_add (mul_le_mul_of_nonneg_left (first_difference hd hR ha hb hA hB)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    (mul_le_mul_of_nonneg_left (first_difference hd hR hb ha hB hA)
      (le_trans (by norm_num) hd.1))).trans_eq ?_
  ring

theorem firstRowsAt_bounded (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R) (hsI : ∀ y, I y ⊆ Ioo 0 R) :
    ∀ y, firstRowsAt d I y ⊆ Ioo 0 R :=
  fun y => Ioo_subset_Ioo_right (firstHeightAt_mem hd hR (hsI y)).2

private theorem first_outside (hd : d ∈ Icc (1/6:ℝ) 0.173) (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) :
    ∀ y, y ∉ Ioo 0 S → firstRowsAt d I y = ∅ :=
  fun y hy => by simp [firstRowsAt, heI y hy, firstHeightAt_empty hd]

/-- Compare the costs on columns by switching to rows, applying the directed
height estimate, and switching back. -/
theorem feeAt_swap_le (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R)
    (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    (∫ x, pairFeeAt d (slice (firstRowsAt d I) x) (slice (firstRowsAt d J) x)) ≤
      (9/8:ℝ) * ∫ x, pairFeeAt d (slice I x) (slice J x) := by
  have hI' := firstRowsAt_graph hd hR hsI hI
  have hJ' := firstRowsAt_graph hd hR hsJ hJ
  have hsI' := firstRowsAt_bounded hd hR hsI
  have hsJ' := firstRowsAt_bounded hd hR hsJ
  have heI' := first_outside hd heI
  have heJ' := first_outside hd heJ
  rw [← feeAt_swap (d := d) hsI' hsJ' heI' heJ' hI' hJ', ← feeAt_swap (d := d) hsI hsJ heI heJ hI hJ,
    ← integral_const_mul]
  refine integral_mono (feeAt_integrable (d := d) hsI' hsJ' heI' heJ' hI' hJ')
    ((feeAt_integrable (d := d) hsI hsJ heI heJ hI hJ).const_mul _) fun y => ?_
  exact first_pairFeeAt_le hd hR (hsI y) (hsJ y) (measurable_prodMk_left hI) (measurable_prodMk_left hJ)

/-- Test the displacement infimum against any set equal a.e. to a prefix. -/
theorem prefix_pair_le_at (hd : d ∈ Icc (1/6:ℝ) 0.173) (A : Set ℝ) {B : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hB : B =ᵐ[volume] Ioo 0 t) : feeAt d A ≤ pairFeeAt d A B := by
  have hA : A =ᵐ[volume] A := Filter.Eventually.of_forall fun _ => Iff.rfl
  have he : pairFeeAt d A B = pairFeeAt d A (Ioo 0 t) := by
    unfold pairFeeAt
    rw [measureReal_congr (hA.diff hB), measureReal_congr (hB.diff hA)]
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo : BddBelow (range fun r : Ici (0:ℝ) => pairFeeAt d A (Ioo 0 r.val)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact add_nonneg (mul_nonneg hc.le measureReal_nonneg)
      (mul_nonneg (le_trans (by norm_num) hd.1) measureReal_nonneg)
  rw [he, feeAt, height, mul_div_cancel₀ _ (by positivity : 2 * Real.log 2 ≠ 0)]
  exact ciInf_le hlo ⟨t, ht⟩

/-- The compressed comparison rows are nested for positive row indices.
A zero or out-of-range index has an empty cut row. -/
theorem cut_prefix_at {s : ℝ → ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hs : ∀ x, s x ∈ Icc (0:ℝ) S) (hm : Measurable s) (x : ℝ) :
    ∃ t ∈ Icc (0:ℝ) S,
      slice (firstRowsAt d (cutFamily R s)) x =ᵐ[volume] Ioo 0 t := by
  have hb (y : ℝ) : cutFamily R s y ⊆ Ioo 0 R := fun _ hw => hw.1
  have hmeas (y : ℝ) : MeasurableSet (cutFamily R s y) := by
    by_cases hy : 0 < y
    · simp only [cutFamily, mem_Ioo, hy, true_and]
      exact measurableSet_Ioo.inter (measurableSet_lt measurable_const hm)
    · simp [cutFamily, mem_Ioo, hy]
  apply downward_prefix hS
  · intro y hy
    by_contra hn
    have he : cutFamily R s y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      exact hn ⟨hw.2.1, hw.2.2.trans_le (hs w).2⟩
    change x ∈ Ioo 0 (firstHeightAt d (cutFamily R s y)) at hy
    simp [he, firstHeightAt_empty hd] at hy
  · intro y hy z hz hzy
    have hincl : cutFamily R s y ⊆ cutFamily R s z :=
      fun _ hw => ⟨hw.1, hz, lt_of_le_of_lt hzy hw.2.2⟩
    have h := firstHeightAt_sub hd hR (hb y) (hb z) (hmeas y) (hmeas z)
    rw [sdiff_eq_empty.mpr hincl, measureReal_empty, mul_zero] at h
    exact ⟨hy.1, hy.2.trans_le (sub_nonpos.mp h)⟩

end JointEntropy
