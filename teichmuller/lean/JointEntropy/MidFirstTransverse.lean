import JointEntropy.MidFirstDefs

/-! Corrected transverse entropy with the same price d on both axes.
Zero-width sections are treated before taking the logarithm. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

def correctedLengthAt (d : ℝ) (A : Set ℝ) : ℝ :=
  volume.real A * Real.exp (-(2 * Real.log 2 * height d A) / volume.real A)

def correctedEntropyAt (d : ℝ) (D : Set ℝ) (I : ℝ → Set ℝ) : ℝ :=
  ∫ x, volume.real (transverse D I x) * (-Real.log (correctedLengthAt d (transverse D I x)))

theorem correctedLengthAt_one_sixth : correctedLengthAt (1/6) = correctedLength := rfl
theorem correctedEntropyAt_one_sixth : correctedEntropyAt (1/6) = correctedEntropy := rfl

variable {d : ℝ}

private theorem logTwo_pos_at : 0 < 2 * Real.log 2 :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- No cancellation of the section length at β = 0. -/
theorem corrected_section_at (hd : d ∈ Icc (1/6:ℝ) 0.173) (A : Set ℝ) :
    volume.real A * (-Real.log (correctedLengthAt d A)) =
      H (volume.real A) + 2 * Real.log 2 * height d A := by
  by_cases ha : volume.real A = 0
  · obtain ⟨hl, hu⟩ := height_at_bounds hd A
    have hz : height d A = 0 := le_antisymm (by simpa [ha] using hu) hl
    rw [ha, hz]; simp
  · rw [correctedLengthAt, Real.log_mul ha (Real.exp_pos _).ne', Real.log_exp]
    unfold H Real.negMulLog
    field_simp
    ring

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}

private theorem transverse_graph_at (hD : MeasurableSet D)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ transverse D I z.1} :=
  (measurable_snd hD).inter (measurable_swap hI)

theorem transverse_height_data_at (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (r : Ici (0 : ℝ)) (hs : ∀ y, I y ⊆ Ioo 0 r.val)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => height d (transverse D I x)) ∧
    Integrable (fun x => height d (transverse D I x)) volume := by
  have ht := transverse_graph_at hD hI
  have hsub : ∀ x, transverse D I x ⊆ Ioo 0 S := fun _ _ hy => hDs hy.1
  have he := row_height hS hsub ht (le_trans (by norm_num) hd.1)
  have hr := (rate_bounds hd).1
  have h01 : ∀ x y, rows (transverse D I) x y ∈ Icc (0:ℝ) 1 :=
    fun _ _ => rowIndicator_mem _ _
  constructor
  · simp_rw [he]
    exact initialHeight_measurable hr (rows_measurable ht) h01
  · have hsup : support (fun x => height d (transverse D I x)) ⊆ Ioo 0 r.val := by
      intro x hx
      by_contra h
      have hzero : transverse D I x = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
      apply hx
      obtain ⟨hl, hu⟩ := height_at_bounds hd (transverse D I x)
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
theorem correctedEntropy_eq_at (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropyAt d D I = entropy volume (occ (volume.restrict D) (rows I)) +
      2 * Real.log 2 * ∫ x, height d (transverse D I x) := by
  have hv := (transverse_height_data_at hd hD hS hDs ⟨R, hR⟩ hs hI).2
  have hu := plain_integrable_at (D := D) hs hI
  unfold correctedEntropyAt entropy
  simp_rw [corrected_section_at hd, transverse_length hI]
  rw [integral_add hu (hv.const_mul _), integral_const_mul]

theorem entropy_le_corrected_at (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    entropy volume (occ (volume.restrict D) (rows I)) ≤ correctedEntropyAt d D I := by
  rw [correctedEntropy_eq_at hd hD hS hDs hR hs hI]
  exact le_add_of_nonneg_right (mul_nonneg logTwo_pos_at.le
    (integral_nonneg fun _ => (height_at_bounds hd _).1))

/-- Fubini gives exactly the manuscript's area integral on the occupied set;
the proof checks absolute integrability even when horizontal lengths approach zero.
Coordinates here are (x,y), with y indexing the original rows. -/
theorem correctedEntropy_eq_area_at (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropyAt d D I =
      ∫ z in {z : ℝ × ℝ | z.2 ∈ D ∧ z.1 ∈ I z.2},
        -Real.log (correctedLengthAt d (transverse D I z.1)) ∂(volume.prod volume) := by
  classical
  let A := transverse D I
  let E := {z : ℝ × ℝ | z.2 ∈ A z.1}
  let C := fun x => -Real.log (correctedLengthAt d (A x))
  let F := E.indicator (fun z => C z.1)
  have hE : MeasurableSet E := transverse_graph_at hD hI
  have hA (x : ℝ) : MeasurableSet (A x) := measurable_prodMk_left hE
  have hf (x : ℝ) : volume (A x) ≠ ⊤ :=
    measure_ne_top_of_subset (show A x ⊆ Ioo 0 S from fun _ hy => hDs hy.1) measure_Ioo_lt_top.ne
  obtain ⟨hm, hv⟩ := transverse_height_data_at hd hD hS hDs ⟨R, hR⟩ hs hI
  have hβ : Measurable (fun x => volume.real (A x)) := by
    dsimp only [A]
    simp_rw [transverse_length hI]
    exact (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
  have hC : Measurable C :=
    (hβ.mul (((measurable_const.mul hm).neg.div hβ).exp)).log.neg
  have hF : Measurable F := (hC.comp measurable_fst).indicator hE
  have hslice (x : ℝ) : (fun y => F (x,y)) = (A x).indicator (fun _ => C x) := by
    funext y
    simp only [F, E, indicator_apply, mem_ofPred_eq]
  have hi : Integrable (fun x => volume.real (A x) * C x) volume := by
    dsimp only [C, A]
    simp_rw [corrected_section_at hd, transverse_length hI]
    exact (plain_integrable_at hs hI).add (hv.const_mul _)
  have hiF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      rw [hslice]
      exact (integrable_indicator_iff (hA x)).mpr (integrableOn_const (hf x))
    · refine hi.norm.congr ?_
      filter_upwards with x
      change ‖volume.real (A x) * C x‖ = ∫ y, ‖(fun t => F (x,t)) y‖
      rw [hslice, norm_mul, Real.norm_eq_abs (volume.real _), abs_of_nonneg measureReal_nonneg]
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hA x), setIntegral_const, smul_eq_mul]
  change correctedEntropyAt d D I = ∫ z in E, C z.1 ∂(volume.prod volume)
  rw [← integral_indicator hE, integral_prod F hiF]
  apply integral_congr_ae
  filter_upwards with x
  change volume.real (A x) * C x = ∫ y, F (x,y)
  rw [hslice, integral_indicator (hA x), setIntegral_const, smul_eq_mul]

end JointEntropy

