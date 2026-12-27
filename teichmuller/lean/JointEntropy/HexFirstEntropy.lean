import JointEntropy.HexFirstSwap
import JointEntropy.HexFirstSwapSelect

/-! Corrected entropy of the compressed diagram at d=0.157. The two
parts, H of transverse occupation and the prefix displacement fee, are
both compared with the same factor 1+ρ. No assumption on the distribution
of the row heights is required. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace JointEntropy.Hex

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}

private theorem rho_nonneg : 0 ≤ ρ :=
  div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

section
private theorem transverse_graph_at (hD : MeasurableSet D)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ transverse D I z.1} :=
  (measurable_snd hD).inter (measurable_swap hI)

theorem transverse_data
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (r : Ici (0 : ℝ)) (hs : ∀ y, I y ⊆ Ioo 0 r.val)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => height 0.157 (transverse D I x)) ∧
    Integrable (fun x => height 0.157 (transverse D I x)) volume := by
  have ht := transverse_graph_at hD hI
  have hsub : ∀ x, transverse D I x ⊆ Ioo 0 S := fun _ _ hy => hDs hy.1
  have he := row_height hS hsub ht (by norm_num : (0:ℝ) ≤ 0.157)
  have hr := rho_nonneg
  have h01 : ∀ x y, rows (transverse D I) x y ∈ Icc (0:ℝ) 1 :=
    fun _ _ => rowIndicator_mem _ _
  constructor
  · simp_rw [he]
    exact initialHeight_measurable hr (rows_measurable ht) h01
  · have hsup : support (fun x => height 0.157 (transverse D I x)) ⊆ Ioo 0 r.val := by
      intro x hx
      by_contra h
      have hzero : transverse D I x = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
      apply hx
      obtain ⟨hl, hu⟩ := height_bounds (transverse D I x)
      exact le_antisymm (by simpa [hzero] using hu) hl
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    simp_rw [he]
    exact initialHeight_integrable hr (rows_measurable ht) h01

variable [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

private theorem plain_integrable_at (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun x => H (occ (volume.restrict D) (rows I) x)) volume := by
  have hsup : support (fun x => H (occ (volume.restrict D) (rows I) x)) ⊆ Ioo 0 R := by
    intro x hx
    by_contra h
    have hzero : transverse D I x = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
    exact hx (by simp [← transverse_length hI, hzero])
  apply (integrableOn_iff_integrable_of_support_subset hsup).mp
  have hi : Integrable (uncurry (rows I))
      ((volume.restrict D).prod (volume.restrict (Ioo 0 R))) :=
    binary_integrable (rows_measurable hI) (fun _ => rowIndicator_binary _ _)
  exact integrable_entropy (occ_integrable hi) (occ_mem_all (fun _ _ => rowIndicator_mem _ _))

/-- The excess is exactly the integrated transverse displacement. -/
theorem corrected_decomposition
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropyAt 0.157 D I = entropy volume (occ (volume.restrict D) (rows I)) +
      2 * Real.log 2 * ∫ x, height 0.157 (transverse D I x) := by
  have hv := (transverse_data hD hS hDs ⟨R, hR⟩ hs hI).2
  have hu := plain_integrable_at (D := D) hs hI
  unfold correctedEntropyAt entropy
  simp_rw [Hex.corrected_section, transverse_length hI]
  rw [integral_add hu (hv.const_mul _), integral_const_mul]
end

/-- Outside D the original row is empty, but a comparison row need not be. -/
private def padded (D : Set ℝ) (I : ℝ → Set ℝ) (y : ℝ) :=
  {x | y ∈ D ∧ x ∈ I y}

private theorem padded_slice (D : Set ℝ) (I : ℝ → Set ℝ) (x : ℝ) :
    slice (padded D I) x = transverse D I x := rfl

private theorem padded_first_slice (D : Set ℝ) (I : ℝ → Set ℝ) (x : ℝ) :
    slice (firstRowsAt 0.157 (padded D I)) x = transverse D (firstRowsAt 0.157 I) x := by
  ext y
  by_cases hy : y ∈ D
  · have he : padded D I y = I y := by ext; simp [padded, hy]
    simp only [slice, transverse, firstRowsAt, mem_ofPred_eq, he, hy, true_and]
  · have he : padded D I y = ∅ := by ext; simp [padded, hy]
    simp [slice, transverse, firstRowsAt, he, hy, compressed_empty]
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
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (1+ρ) * (b + R * ε)) :
    a ≤ (1+ρ) * b := by
  have hc : Continuous (fun ε : ℝ => (1+ρ) * (b + R * ε)) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => (1+ρ) * (b + R * ε)) (𝓝[>] 0) (𝓝 ((1+ρ) * b)) := by
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

/-- The corrected fee alone obeys the same factor as the ordinary entropy.
All row and column comparisons use the very same near-optimal prefix family. -/
theorem compression_fee (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∫ x, feeAt 0.157 (transverse D (firstRowsAt 0.157 I) x)) ≤
      (1+ρ) * ∫ x, feeAt 0.157 (transverse D I x) := by
  have hi : ∀ y, padded D I y ⊆ Ioo 0 R := fun y _ hx => hs y hx.2
  have he : ∀ y, y ∉ Ioo 0 S → padded D I y = ∅ := fun y hy =>
    eq_empty_iff_forall_notMem.mpr fun _ hx => hy (hDs hx.1)
  have hg : MeasurableSet {z : ℝ × ℝ | z.2 ∈ padded D I z.1} := (measurable_fst hD).inter hI
  have hu : Integrable (fun x => feeAt 0.157 (slice (padded D I) x)) volume :=
    (transverse_data hD hS hDs ⟨R, hR⟩ hs hI).2.const_mul _
  have hv : Integrable (fun x => feeAt 0.157 (slice (firstRowsAt 0.157 (padded D I)) x)) volume := by
    simp_rw [padded_first_slice]
    exact (transverse_data hD hS hDs ⟨R, hR⟩ (compressed_bounded hR hs)
      (compressed_graph hR hs hI)).2.const_mul _
  simp_rw [← padded_slice D I, ← padded_first_slice D I]
  refine close_fee_error R fun ε hε => ?_
  obtain ⟨s, hm, hs', hcut⟩ := select_prefix_at hR hS hi he hg hε
  obtain ⟨hj, hj', hJ⟩ := cut_data hs' hm R
  have heF {U : ℝ → Set ℝ} (hu : ∀ y, y ∉ Ioo 0 S → U y = ∅) :
      ∀ y, y ∉ Ioo 0 S → firstRowsAt 0.157 U y = ∅ :=
    fun y hy => by simp [firstRowsAt, hu y hy, compressed_empty]
  have hcost := feeAt_slice_integrable (d := 0.157) hi hj he hj' hg hJ
  have hfirst := feeAt_slice_integrable (d := 0.157) (compressed_bounded hR hi) (compressed_bounded hR hj)
    (heF he) (heF hj') (compressed_graph hR hi hg) (compressed_graph hR hj hJ)
  have herror : Integrable ((Ioo (0:ℝ) R).indicator (fun _ => ε)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  refine (integral_mono hv hfirst (fun x => ?_)).trans ?_
  · obtain ⟨t, ht, hc⟩ := compressed_cut_prefix hR hS hs' hm x
    exact hex_prefix_pair _ ht.1 hc
  refine (compressed_fee_swap hR hi hj he hj' hg hJ).trans (mul_le_mul_of_nonneg_left ?_ compression_nonneg)
  refine (integral_mono hcost (hu.add herror) hcut).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hu herror, integral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hR]

/-- alternate.md §2.2 (6), second bound. The uncorrected entropy and the
horizontal displacement are each bounded independently by the same factor. -/
theorem compression_entropy [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropyAt 0.157 D (firstRowsAt 0.157 I) ≤ (1+ρ) * correctedEntropyAt 0.157 D I := by
  have hf := compression_fee hD hS hDs hR hs hI
  unfold feeAt at hf
  rw [integral_const_mul, integral_const_mul] at hf
  rw [corrected_decomposition hD hS hDs hR (compressed_bounded hR hs) (compressed_graph hR hs hI),
    corrected_decomposition hD hS hDs hR hs hI, mul_add (1+ρ)]
  exact add_le_add (plain_first hR hs hI) hf

/-- six-large.md §1 in the finite-family interface used by the sheet test. -/
theorem entropy_first {U : Set ℝ} (hU : MeasurableSet U) (hlen : volume U = 1)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (_hf : (range I).Finite) :
    correctedEntropyAt 0.157 U (firstRowsAt 0.157 I) ≤ (1+ρ)*correctedEntropyAt 0.157 U I := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  exact compression_entropy hU hS hUs hR hs hI

end JointEntropy.Hex
