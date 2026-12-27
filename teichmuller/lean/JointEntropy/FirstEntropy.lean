import JointEntropy.FirstHeight
import JointEntropy.TentPair
import JointEntropy.TentIntegral

/-! Plain column entropy of the first layer, alternate.md §2.2.
Only heights and first-layer columns are compared; the horizontal
displacement part of corrected entropy is a separate estimate. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {I : Y → Set ℝ} {R : ℝ}

omit [MeasurableSpace Y] in
private theorem row_support (hs : ∀ y, I y ⊆ Ioo 0 R) :
    ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
  fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))

omit [IsProbabilityMeasure δ] in
/-- The positive superlevel length is exactly the compressed occupancy.
The whole level integral lives on the same window as the input diagram. -/
private theorem tent_level_first (hs : ∀ y, firstRows I y ⊆ Ioo 0 R)
    (hi : MeasurableSet {z : Y × ℝ | z.2 ∈ firstRows I z.1})
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioo 0 R, tent t (occ δ (rows (firstRows I)) x)) =
      ∫ x in Ioi (0 : ℝ), tent t (level δ (fun y => firstHeight (I y)) x) := by
  have hz (x : ℝ) (hx : x ∉ Ioo 0 R) : tent t (occ δ (rows (firstRows I)) x) = 0 := by
    simp [occ, row_support hs _ x hx, tent, min_eq_right ht]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hz' (x : ℝ) (hx : x ∉ Ioi (0:ℝ)) : tent t (occ δ (rows (firstRows I)) x) = 0 :=
    hz x (fun h => hx h.1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [row_section hi, firstRows, mem_Ioo, mem_Ioi.mp hx, true_and, level]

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
theorem first_entropy (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    entropy volume (occ δ (rows (firstRows I))) ≤ (9/8:ℝ) * entropy volume (occ δ (rows I)) := by
  have hmem := fun y => firstHeight_mem hR (hs y)
  have hs' : ∀ y, firstRows I y ⊆ Ioo 0 R :=
    fun y _ hx => ⟨hx.1, hx.2.trans_le (hmem y).2⟩
  have hi := firstRows_graph hR hs hI
  have hm := firstHeight_measurable hR hs hI
  have hf : Integrable (fun y => firstHeight (I y)) δ := by
    refine Integrable.of_bound hm.aestronglyMeasurable R ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hmem y).1]
    exact (hmem y).2
  have hgeo (y z : Y) : firstHeight (I y) - firstHeight (I z) ≤
      ∫ x in Ioo 0 R, diffCost (9/8) 0 (rows I y x) (rows I z x) := by
    rw [one_sided_cost hs hI]
    exact firstHeight_sub hR (hs y) (hs z) (measurable_prodMk_left hI) (measurable_prodMk_left hI)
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
