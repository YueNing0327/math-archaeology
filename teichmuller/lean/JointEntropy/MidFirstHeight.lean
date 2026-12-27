import JointEntropy.MidFirstDefs
import JointEntropy.TentPair
import JointEntropy.TentIntegral

/-! Uniform first-row geometry for d ∈ [1/6, 0.173]. The reversed
height difference introduces rate d ≤ 1/8 on A \ B. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy
variable {d : ℝ}

theorem firstHeightAt_bounds (hd : d ∈ Icc (1/6:ℝ) 0.173) (A : Set ℝ) :
    firstHeightAt d A ∈ Icc (0:ℝ) (volume.real A) := by
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := height_at_bounds hd A
  refine ⟨sub_nonneg.mpr (h.2.trans ((div_le_iff₀ (by positivity)).mpr ?_)),
    sub_le_self _ h.1⟩
  linarith only [mul_nonneg hc.le (measureReal_nonneg (μ := volume) (s := A))]

theorem firstHeightAt_empty (hd : d ∈ Icc (1/6:ℝ) 0.173) : firstHeightAt d ∅ = 0 := by
  simpa using firstHeightAt_bounds hd ∅

theorem firstHeightAt_mem {A : Set ℝ} {R : ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R) :
    firstHeightAt d A ∈ Icc (0:ℝ) R := by
  have h := firstHeightAt_bounds hd A
  exact ⟨h.1, (h.2.trans (measureReal_mono hs measure_Ioo_lt_top.ne)).trans_eq
    (by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR])⟩

theorem firstHeightAt_sub {A B : Set ℝ} {R : ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173) (_hR : 0 ≤ R)
    (ha : A ⊆ Ioo 0 R) (hb : B ⊆ Ioo 0 R)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    firstHeightAt d A - firstHeightAt d B ≤ (9/8:ℝ) * volume.real (A \ B) := by
  have hfa := measure_ne_top_of_subset ha (measure_Ioo_lt_top (μ := volume)).ne
  have hfb := measure_ne_top_of_subset hb (measure_Ioo_lt_top (μ := volume)).ne
  have hr := rate_bounds hd
  have hv := prefixHeight_sub_le hr.1 initialRow_integrable initialRow_mem
    (rowIndicator_integrable hB hfb) (rowIndicator_integrable hA hfa)
    (rowIndicator_mem B) (rowIndicator_mem A)
  rw [integral_diffCost_indicator hB hA hfb hfa] at hv
  have ha' := measureReal_inter_add_sdiff hB hfa
  have hb' := measureReal_inter_add_sdiff hA hfb
  rw [inter_comm] at hb'
  unfold firstHeightAt height
  rw [displacement_div_eq_prefixHeight hA hfa (Real.log_pos (by norm_num)),
    displacement_div_eq_prefixHeight hB hfb (Real.log_pos (by norm_num))]
  unfold rate at hv hr
  linarith only [hv, ha', hb', (measureReal_nonneg (μ := volume) (s := B \ A)),
    mul_le_mul_of_nonneg_right hr.2 (measureReal_nonneg (μ := volume) (s := A \ B))]

theorem firstHeightAt_measurable {Y : Type*} [MeasurableSpace Y] {I : Y → Set ℝ} {R : ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun y => firstHeightAt d (I y)) := by
  have hl : Measurable (fun y => volume.real (I y)) :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have he := row_height hR hs hI (le_trans (by norm_num : (0:ℝ) ≤ 1/6) hd.1)
  have hr := (rate_bounds hd).1
  simp_rw [firstHeightAt, he]
  exact hl.sub (initialHeight_measurable hr (rows_measurable hI) (fun y => rowIndicator_mem (I y)))

theorem firstRowsAt_graph {Y : Type*} [MeasurableSpace Y] {I : Y → Set ℝ} {R : ℝ} (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : Y × ℝ | z.2 ∈ firstRowsAt d I z.1} := by
  have hm := firstHeightAt_measurable hd hR hs hI
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd (hm.comp measurable_fst))

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {I : Y → Set ℝ} {R : ℝ}

omit [MeasurableSpace Y] in
private theorem row_support (hs : ∀ y, I y ⊆ Ioo 0 R) :
    ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
  fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))

omit [IsProbabilityMeasure δ] in
/-- The positive superlevel length is exactly the compressed occupancy.
The whole level integral lives on the same window as the input diagram. -/
private theorem tent_level_first (hs : ∀ y, firstRowsAt d I y ⊆ Ioo 0 R)
    (hi : MeasurableSet {z : Y × ℝ | z.2 ∈ firstRowsAt d I z.1})
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioo 0 R, tent t (occ δ (rows (firstRowsAt d I)) x)) =
      ∫ x in Ioi (0 : ℝ), tent t (level δ (fun y => firstHeightAt d (I y)) x) := by
  have hz (x : ℝ) (hx : x ∉ Ioo 0 R) : tent t (occ δ (rows (firstRowsAt d I)) x) = 0 := by
    simp [occ, row_support hs _ x hx, tent, min_eq_right ht]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hz' (x : ℝ) (hx : x ∉ Ioi (0:ℝ)) : tent t (occ δ (rows (firstRowsAt d I)) x) = 0 :=
    hz x (fun h => hx h.1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [row_section hi, firstRowsAt, mem_Ioo, mem_Ioi.mp hx, true_and, level]

private theorem one_sided_cost (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (y z : Y) :
    (∫ x in Ioo 0 R, diffCost (9/8) 0 (rows I y x) (rows I z x)) =
      (9/8:ℝ) * volume.real (I y \ I z) := by
  have hi (w : Y) : MeasurableSet (I w) := measurable_prodMk_left hI
  have hz (w : Y) : (volume.restrict (Ioo 0 R)) (I w) ≠ ⊤ :=
    measure_ne_top _ _
  unfold rows
  rw [integral_diffCost_indicator (hi y) (hi z) (hz y) (hz z),
      measureReal_restrict_apply ((hi y).diff (hi z)),
      inter_eq_self_of_subset_left (sdiff_subset.trans (hs y)), zero_mul, add_zero]

/-- First-layer entropy bound on the entire horizontal axis. Neither the row law
nor the distribution of heights is required to be atomless. -/
theorem first_entropy_at (hd : d ∈ Icc (1/6:ℝ) 0.173) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    entropy volume (occ δ (rows (firstRowsAt d I))) ≤ (9/8:ℝ) * entropy volume (occ δ (rows I)) := by
  have hmem := fun y => firstHeightAt_mem hd hR (hs y)
  have hs' : ∀ y, firstRowsAt d I y ⊆ Ioo 0 R :=
    fun y _ hx => ⟨hx.1, hx.2.trans_le (hmem y).2⟩
  have hi := firstRowsAt_graph hd hR hs hI
  have hm := firstHeightAt_measurable hd hR hs hI
  have hf : Integrable (fun y => firstHeightAt d (I y)) δ := by
    refine Integrable.of_bound hm.aestronglyMeasurable R ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hmem y).1]
    exact (hmem y).2
  have hgeo (y z : Y) : firstHeightAt d (I y) - firstHeightAt d (I z) ≤
      ∫ x in Ioo 0 R, diffCost (9/8) 0 (rows I y x) (rows I z x) := by
    rw [one_sided_cost hs hI]
    exact firstHeightAt_sub hd hR (hs y) (hs z) (measurable_prodMk_left hI) (measurable_prodMk_left hI)
  rw [entropy_restrict (row_support hs'), entropy_restrict (row_support hs)]
  refine entropy_of_tents (rows_measurable hi).stronglyMeasurable.integral_prod_left.measurable
    (occ_mem_all (fun _ _ => rowIndicator_mem _ _))
    (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
    (occ_mem_all (fun _ _ => rowIndicator_mem _ _)) ?_
  intro t ht
  rw [tent_level_first hs' hi ht.1.le]
  exact tent_pair hm hf (fun y => (hmem y).1) (rows_measurable hI)
    (fun y => rowIndicator_binary (I y)) (by norm_num) hgeo ht

end JointEntropy
