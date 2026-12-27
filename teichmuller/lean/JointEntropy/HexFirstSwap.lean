import JointEntropy.HexFirstEntropyHeight
import JointEntropy.MidFirstSwap

/-! Fubini for the d = 0.157 pair fee. The underlying two difference-set
identities hold for any d, while the directed estimates here use exactly
the 0.157 height on each row, even on comparison rows. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Hex

variable {I J : ℝ → Set ℝ} {R S : ℝ}

theorem compression_nonneg : 0 ≤ 1+ρ :=
  add_nonneg zero_le_one (div_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))

private theorem first_difference {A B : Set ℝ} (hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume.real (Ioo 0 (firstHeightAt 0.157 A) \ Ioo 0 (firstHeightAt 0.157 B)) ≤
      (1+ρ) * volume.real (A \ B) := by
  rcases le_total (firstHeightAt 0.157 A) (firstHeightAt 0.157 B) with h | h
  · rw [sdiff_eq_empty.mpr (Ioo_subset_Ioo_right h), measureReal_empty]
    exact mul_nonneg compression_nonneg measureReal_nonneg
  · rw [measureReal_sdiff (Ioo_subset_Ioo_right h) measurableSet_Ioo measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero, sub_zero,
      max_eq_left (compressed_mem hR ha).1, max_eq_left (compressed_mem hR hb).1]
    exact compressed_sub hR ha hb hA hB

/-- The 1+ρ bound holds in each direction, before either cost is weighted. -/
theorem compressed_pair_le {A B : Set ℝ} (hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairFeeAt 0.157 (Ioo 0 (firstHeightAt 0.157 A)) (Ioo 0 (firstHeightAt 0.157 B)) ≤ (1+ρ) * pairFeeAt 0.157 A B := by
  unfold pairFeeAt
  refine (add_le_add (mul_le_mul_of_nonneg_left (first_difference hR ha hb hA hB)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    (mul_le_mul_of_nonneg_left (first_difference hR hb ha hB hA)
      (by norm_num : (0:ℝ) ≤ 0.157))).trans_eq ?_
  ring

theorem compressed_bounded (hR : 0 ≤ R) (hsI : ∀ y, I y ⊆ Ioo 0 R) :
    ∀ y, firstRowsAt 0.157 I y ⊆ Ioo 0 R :=
  fun y => Ioo_subset_Ioo_right (compressed_mem hR (hsI y)).2

private theorem first_outside (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) :
    ∀ y, y ∉ Ioo 0 S → firstRowsAt 0.157 I y = ∅ :=
  fun y hy => by simp [firstRowsAt, heI y hy, compressed_empty]

/-- Compare the costs on columns by switching to rows, applying the directed
height estimate, and switching back. -/
theorem compressed_fee_swap (hR : 0 ≤ R)
    (hsI : ∀ y, I y ⊆ Ioo 0 R) (hsJ : ∀ y, J y ⊆ Ioo 0 R)
    (heI : ∀ y, y ∉ Ioo 0 S → I y = ∅) (heJ : ∀ y, y ∉ Ioo 0 S → J y = ∅)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1}) :
    (∫ x, pairFeeAt 0.157 (slice (firstRowsAt 0.157 I) x) (slice (firstRowsAt 0.157 J) x)) ≤
      (1+ρ) * ∫ x, pairFeeAt 0.157 (slice I x) (slice J x) := by
  have hI' := compressed_graph hR hsI hI
  have hJ' := compressed_graph hR hsJ hJ
  have hsI' := compressed_bounded hR hsI
  have hsJ' := compressed_bounded hR hsJ
  have heI' := first_outside heI
  have heJ' := first_outside heJ
  rw [← feeAt_swap (d := 0.157) hsI' hsJ' heI' heJ' hI' hJ', ← feeAt_swap (d := 0.157) hsI hsJ heI heJ hI hJ,
    ← integral_const_mul]
  refine integral_mono (feeAt_integrable (d := 0.157) hsI' hsJ' heI' heJ' hI' hJ')
    ((feeAt_integrable (d := 0.157) hsI hsJ heI heJ hI hJ).const_mul _) fun y => ?_
  exact compressed_pair_le hR (hsI y) (hsJ y) (measurable_prodMk_left hI) (measurable_prodMk_left hJ)

/-- Test the displacement infimum against any set equal a.e. to a prefix. -/
theorem hex_prefix_pair (A : Set ℝ) {B : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hB : B =ᵐ[volume] Ioo 0 t) : feeAt 0.157 A ≤ pairFeeAt 0.157 A B := by
  have hA : A =ᵐ[volume] A := Filter.Eventually.of_forall fun _ => Iff.rfl
  have he : pairFeeAt 0.157 A B = pairFeeAt 0.157 A (Ioo 0 t) := by
    unfold pairFeeAt
    rw [measureReal_congr (hA.diff hB), measureReal_congr (hB.diff hA)]
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo : BddBelow (range fun r : Ici (0:ℝ) => pairFeeAt 0.157 A (Ioo 0 r.val)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact add_nonneg (mul_nonneg hc.le measureReal_nonneg)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.157) measureReal_nonneg)
  rw [he, feeAt, height, mul_div_cancel₀ _ (by positivity : 2 * Real.log 2 ≠ 0)]
  exact ciInf_le hlo ⟨t, ht⟩

/-- The compressed comparison rows are nested for positive row indices.
A zero or out-of-range index has an empty cut row. -/
theorem compressed_cut_prefix {s : ℝ → ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hs : ∀ x, s x ∈ Icc (0:ℝ) S) (hm : Measurable s) (x : ℝ) :
    ∃ t ∈ Icc (0:ℝ) S,
      slice (firstRowsAt 0.157 (cutFamily R s)) x =ᵐ[volume] Ioo 0 t := by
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
    change x ∈ Ioo 0 (firstHeightAt 0.157 (cutFamily R s y)) at hy
    simp [he, compressed_empty] at hy
  · intro y hy z hz hzy
    have hincl : cutFamily R s y ⊆ cutFamily R s z :=
      fun _ hw => ⟨hw.1, hz, lt_of_le_of_lt hzy hw.2.2⟩
    have h := compressed_sub hR (hb y) (hb z) (hmeas y) (hmeas z)
    rw [sdiff_eq_empty.mpr hincl, measureReal_empty, mul_zero] at h
    exact ⟨hy.1, hy.2.trans_le (sub_nonpos.mp h)⟩

end JointEntropy.Hex
