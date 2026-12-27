import JointEntropy.FirstDefs

/-!
# First-layer height and its directed row estimate

For the first-layer profile |A| - v(A), one must bound v(B) - v(A),
not the difference with A and B in the original order. The excess of B over A
then has coefficient -1/2 and can be discarded.
-/

noncomputable section
open MeasureTheory Set
namespace JointEntropy

/-- Testing the empty prefix needs no measurability of the row. -/
private theorem firstHeight_bounds (A : Set ℝ) :
    firstHeight A ∈ Icc (0 : ℝ) (volume.real A) := by
  let cost (s : Ici (0:ℝ)) := Real.log 2 * volume.real (A \ Ioo 0 s.val) +
    (1/6 : ℝ) * volume.real (Ioo 0 s.val \ A)
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn (s : Ici (0:ℝ)) : 0 ≤ cost s :=
    add_nonneg (mul_nonneg hc.le measureReal_nonneg) (mul_nonneg (by norm_num) measureReal_nonneg)
  have hlow : BddBelow (range cost) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hn s⟩
  have htest : (⨅ s, cost s) ≤ Real.log 2 * volume.real A :=
    (ciInf_le hlow ⟨0, mem_Ici.mpr le_rfl⟩).trans_eq (by simp [cost])
  change volume.real A - (⨅ s, cost s) / (2 * Real.log 2) ∈ Icc 0 (volume.real A)
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_),
    sub_le_self _ (div_nonneg (le_ciInf hn) (by positivity))⟩
  linarith only [htest, mul_nonneg hc.le (measureReal_nonneg (μ := volume) (s := A))]

@[simp] theorem firstHeight_empty : firstHeight ∅ = 0 := by
  simpa using firstHeight_bounds ∅

theorem firstHeight_mem {A : Set ℝ} {R : ℝ} (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R) :
    firstHeight A ∈ Icc (0:ℝ) R := by
  have h := firstHeight_bounds A
  exact ⟨h.1, (h.2.trans (measureReal_mono hs measure_Ioo_lt_top.ne)).trans_eq
    (by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR])⟩

theorem firstHeight_sub {A B : Set ℝ} {R : ℝ} (_hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    firstHeight A - firstHeight B ≤ (9/8:ℝ) * volume.real (A \ B) := by
  have hfa := measure_ne_top_of_subset ha (measure_Ioo_lt_top (μ := volume)).ne
  have hfb := measure_ne_top_of_subset hb (measure_Ioo_lt_top (μ := volume)).ne
  have hr := rate_bounds (d := 1/6) ⟨le_rfl, by norm_num⟩
  have hv := prefixHeight_sub_le hr.1 initialRow_integrable initialRow_mem
    (rowIndicator_integrable hB hfb) (rowIndicator_integrable hA hfa)
    (rowIndicator_mem B) (rowIndicator_mem A)
  rw [integral_diffCost_indicator hB hA hfb hfa] at hv
  have ha' := measureReal_inter_add_sdiff hB hfa
  have hb' := measureReal_inter_add_sdiff hA hfb
  rw [inter_comm] at hb'
  unfold firstHeight height
  rw [displacement_div_eq_prefixHeight hA hfa (Real.log_pos (by norm_num)),
    displacement_div_eq_prefixHeight hB hfb (Real.log_pos (by norm_num))]
  unfold rate at hv hr
  linarith only [hv, ha', hb', (measureReal_nonneg (μ := volume) (s := B \ A)),
    mul_le_mul_of_nonneg_right hr.2 (measureReal_nonneg (μ := volume) (s := A \ B))]

theorem firstHeight_measurable {Y : Type*} [MeasurableSpace Y] {I : Y → Set ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun y => firstHeight (I y)) := by
  have hl : Measurable (fun y => volume.real (I y)) :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have he := row_height hR hs hI (by norm_num : (0:ℝ) ≤ 1/6)
  have hr := (rate_bounds (d := 1/6) ⟨le_rfl, by norm_num⟩).1
  simp_rw [firstHeight, he]
  exact hl.sub (initialHeight_measurable hr (rows_measurable hI) (fun y => rowIndicator_mem (I y)))

theorem firstRows_graph {Y : Type*} [MeasurableSpace Y] {I : Y → Set ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : Y × ℝ | z.2 ∈ firstRows I z.1} := by
  have hm := firstHeight_measurable hR hs hI
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd (hm.comp measurable_fst))

end JointEntropy
