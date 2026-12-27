import JointEntropy.MidFirstSwap
import JointEntropy.MidFirstSelection
import JointEntropy.MidFirstTransverse

/-! Corrected first-layer entropy at the physical displacement price d.
This proves the multiplier in unified_mid.md §2 including d = 0.173.
The same d is used on both axes, including the comparison rows in the gaps
of the original base. No optimal or measurable cuts are assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S d : ℝ}

/-- Outside D the original row is empty, but a comparison row need not be. -/
private def padded (D : Set ℝ) (I : ℝ → Set ℝ) (y : ℝ) :=
  {x | y ∈ D ∧ x ∈ I y}

private theorem padded_slice (D : Set ℝ) (I : ℝ → Set ℝ) (x : ℝ) :
    slice (padded D I) x = transverse D I x := rfl

private theorem padded_first_slice (hd : d ∈ Icc (1/6:ℝ) 0.173) (D : Set ℝ) (I : ℝ → Set ℝ) (x : ℝ) :
    slice (firstRowsAt d (padded D I)) x = transverse D (firstRowsAt d I) x := by
  ext y
  by_cases hy : y ∈ D
  · have he : padded D I y = I y := by ext; simp [padded, hy]
    simp only [slice, transverse, firstRowsAt, mem_ofPred_eq, he, hy, true_and]
  · have he : padded D I y = ∅ := by ext; simp [padded, hy]
    simp [slice, transverse, firstRowsAt, he, hy, firstHeightAt_empty hd]
    exact fun hx => hx.le

private theorem cut_data {s : ℝ → ℝ} (hs : ∀ x, s x ∈ Icc (0:ℝ) S)
    (hm : Measurable s) (R : ℝ) :
    (∀ y, cutFamily R s y ⊆ Ioo 0 R) ∧ (∀ y, y ∉ Ioo 0 S → cutFamily R s y = ∅) ∧
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ cutFamily R s z.1} := by
  refine ⟨fun _ _ hx => hx.1, ?_, ?_⟩
  · intro y hy
    exact eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨hx.2.1, hx.2.2.trans_le (hs x).2⟩
  · exact (measurable_snd measurableSet_Ioo).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
        (measurableSet_lt measurable_fst (hm.comp measurable_snd)))

private theorem close_fee_error {a b : ℝ} (R : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (9/8:ℝ) * (b + R * ε)) :
    a ≤ (9/8:ℝ) * b := by
  have hc : Continuous (fun ε : ℝ => (9/8:ℝ) * (b + R * ε)) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => (9/8:ℝ) * (b + R * ε)) (𝓝[>] 0) (𝓝 ((9/8:ℝ) * b)) := by
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

/-- The corrected fee alone obeys the same factor as the ordinary entropy.
All row and column comparisons use the very same near-optimal prefix family. -/
theorem first_fee_at (hd : d ∈ Icc (1/6:ℝ) 0.173) (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∫ x, feeAt d (transverse D (firstRowsAt d I) x)) ≤
      (9/8:ℝ) * ∫ x, feeAt d (transverse D I x) := by
  have hi : ∀ y, padded D I y ⊆ Ioo 0 R := fun y _ hx => hs y hx.2
  have he : ∀ y, y ∉ Ioo 0 S → padded D I y = ∅ := fun y hy =>
    eq_empty_iff_forall_notMem.mpr fun _ hx => hy (hDs hx.1)
  have hg : MeasurableSet {z : ℝ × ℝ | z.2 ∈ padded D I z.1} := (measurable_fst hD).inter hI
  have hu : Integrable (fun x => feeAt d (slice (padded D I) x)) volume :=
    (transverse_height_data_at hd hD hS hDs ⟨R, hR⟩ hs hI).2.const_mul _
  have hv : Integrable (fun x => feeAt d (slice (firstRowsAt d (padded D I)) x)) volume := by
    simp_rw [padded_first_slice hd]
    exact (transverse_height_data_at hd hD hS hDs ⟨R, hR⟩ (firstRowsAt_bounded hd hR hs)
      (firstRowsAt_graph hd hR hs hI)).2.const_mul _
  simp_rw [← padded_slice D I, ← padded_first_slice hd D I]
  refine close_fee_error R fun ε hε => ?_
  obtain ⟨s, hm, hs', hcut⟩ := select_prefix_at hd hR hS hi he hg hε
  obtain ⟨hj, hj', hJ⟩ := cut_data hs' hm R
  have heF {U : ℝ → Set ℝ} (hu : ∀ y, y ∉ Ioo 0 S → U y = ∅) :
      ∀ y, y ∉ Ioo 0 S → firstRowsAt d U y = ∅ :=
    fun y hy => by simp [firstRowsAt, hu y hy, firstHeightAt_empty hd]
  have hcost := feeAt_slice_integrable (d := d) hi hj he hj' hg hJ
  have hfirst := feeAt_slice_integrable (d := d) (firstRowsAt_bounded hd hR hi) (firstRowsAt_bounded hd hR hj)
    (heF he) (heF hj') (firstRowsAt_graph hd hR hi hg) (firstRowsAt_graph hd hR hj hJ)
  have herror : Integrable ((Ioo (0:ℝ) R).indicator (fun _ => ε)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  refine (integral_mono hv hfirst (fun x => ?_)).trans ?_
  · obtain ⟨t, ht, hc⟩ := cut_prefix_at hd hR hS hs' hm x
    exact prefix_pair_le_at hd _ ht.1 hc
  refine (feeAt_swap_le hd hR hi hj he hj' hg hJ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (integral_mono hcost (hu.add herror) hcut).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hu herror, integral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hR]

/-- alternate.md §2.2 (6), second bound. The uncorrected entropy and the
horizontal displacement are each bounded independently by the same factor. -/
theorem first_corrected_at [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]
    (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropyAt d D (firstRowsAt d I) ≤ (9/8:ℝ) * correctedEntropyAt d D I := by
  have hf := first_fee_at hd hD hS hDs hR hs hI
  unfold feeAt at hf
  rw [integral_const_mul, integral_const_mul] at hf
  rw [correctedEntropy_eq_at hd hD hS hDs hR (firstRowsAt_bounded hd hR hs) (firstRowsAt_graph hd hR hs hI),
    correctedEntropy_eq_at hd hD hS hDs hR hs hI, mul_add (9/8:ℝ)]
  exact add_le_add (first_entropy_at hd hR hs hI) hf

/-- The physical first-layer multiplier, with no geometric estimate or
coefficient bound required as additional input. -/
theorem mid_first_corrected [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropyAt 0.173 D (firstRowsAt 0.173 I) ≤
      (9/8:ℝ) * correctedEntropyAt 0.173 D I :=
  first_corrected_at (by norm_num) hD hS hDs hR hs hI

end JointEntropy

