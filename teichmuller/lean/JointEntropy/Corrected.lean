import JointEntropy.Bounded

/-! The corrected transverse entropy of budget.md and seven-next.md §2.
The logarithm is evaluated at the true corrected length. We derive both the
exact correction term and the integral over the occupied plane region. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

/-- Horizontal section at x; the original family I is indexed by y. -/
def transverse (D : Set ℝ) (I : ℝ → Set ℝ) (x : ℝ) : Set ℝ := {y | y ∈ D ∧ x ∈ I y}

/-- budget.md: L = β exp(-δ/β) with δ = 2 log(2) v. -/
def correctedLength (A : Set ℝ) : ℝ :=
  volume.real A * Real.exp (-(2 * Real.log 2 * height (1/6) A) / volume.real A)

def correctedEntropy (D : Set ℝ) (I : ℝ → Set ℝ) : ℝ :=
  ∫ x, volume.real (transverse D I x) * (-Real.log (correctedLength (transverse D I x)))

private theorem logTwo_pos : 0 < 2 * Real.log 2 :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- The empty comparison prefix gives a zero upper bound at length zero. -/
private theorem transverse_height_bounds (A : Set ℝ) :
    0 ≤ height (1/6) A ∧ height (1/6) A ≤ Real.log 2 * volume.real A / (2 * Real.log 2) := by
  let cost (s : Ici (0 : ℝ)) := Real.log 2 * volume.real (A \ Ioo 0 s.val) +
    (1/6 : ℝ) * volume.real (Ioo 0 s.val \ A)
  have hn (s : Ici (0 : ℝ)) : 0 ≤ cost s :=
    add_nonneg (mul_nonneg (Real.log_pos (by norm_num)).le measureReal_nonneg)
      (mul_nonneg (by norm_num) measureReal_nonneg)
  have hlow : BddBelow (range cost) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hn s⟩
  refine ⟨div_nonneg (le_ciInf hn) logTwo_pos.le, div_le_div_of_nonneg_right ?_ logTwo_pos.le⟩
  exact (ciInf_le hlow ⟨0, mem_Ici.mpr le_rfl⟩).trans_eq (by simp [cost])

/-- No cancellation of the section length at β = 0. -/
theorem corrected_section (A : Set ℝ) :
    volume.real A * (-Real.log (correctedLength A)) =
      H (volume.real A) + 2 * Real.log 2 * height (1/6) A := by
  by_cases ha : volume.real A = 0
  · obtain ⟨hl, hu⟩ := transverse_height_bounds A
    have hz : height (1/6) A = 0 := le_antisymm (by simpa [ha] using hu) hl
    rw [ha, hz]; simp
  · rw [correctedLength, Real.log_mul ha (Real.exp_pos _).ne', Real.log_exp]
    unfold H Real.negMulLog
    field_simp
    ring

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}

theorem transverse_length (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (x : ℝ) :
    volume.real (transverse D I x) = occ (volume.restrict D) (rows I) x := by
  have hm : MeasurableSet {y | x ∈ I y} := measurable_prodMk_right hI
  rw [row_section hI, measureReal_restrict_apply hm, inter_comm]
  rfl

private theorem transverse_graph (hD : MeasurableSet D)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ transverse D I z.1} :=
  (measurable_snd hD).inter (measurable_swap hI)

theorem transverse_height_data
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (r : Ici (0 : ℝ)) (hs : ∀ y, I y ⊆ Ioo 0 r.val)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => height (1/6) (transverse D I x)) ∧
    Integrable (fun x => height (1/6) (transverse D I x)) volume := by
  have ht := transverse_graph hD hI
  have hsub : ∀ x, transverse D I x ⊆ Ioo 0 S := fun _ _ hy => hDs hy.1
  have he := row_height hS hsub ht (show (0:ℝ) ≤ 1/6 by norm_num)
  have hr : 0 ≤ rate (1/6) := (rate_bounds ⟨le_rfl, by norm_num⟩).1
  have h01 : ∀ x y, rows (transverse D I) x y ∈ Icc (0:ℝ) 1 :=
    fun _ _ => rowIndicator_mem _ _
  constructor
  · simp_rw [he]
    exact initialHeight_measurable hr (rows_measurable ht) h01
  · have hsup : support (fun x => height (1/6) (transverse D I x)) ⊆ Ioo 0 r.val := by
      intro x hx
      by_contra h
      have hzero : transverse D I x = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
      apply hx
      obtain ⟨hl, hu⟩ := transverse_height_bounds (transverse D I x)
      exact le_antisymm (by simpa [hzero] using hu) hl
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    simp_rw [he]
    exact initialHeight_integrable hr (rows_measurable ht) h01

variable [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

private theorem transverse_entropy_integrable (hs : ∀ y, I y ⊆ Ioo 0 R)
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
theorem correctedEntropy_eq (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropy D I = entropy volume (occ (volume.restrict D) (rows I)) +
      2 * Real.log 2 * ∫ x, height (1/6) (transverse D I x) := by
  have hv := (transverse_height_data hD hS hDs ⟨R, hR⟩ hs hI).2
  have hu := transverse_entropy_integrable (D := D) hs hI
  unfold correctedEntropy entropy
  simp_rw [corrected_section, transverse_length hI]
  rw [integral_add hu (hv.const_mul _), integral_const_mul]

theorem entropy_le_corrected (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    entropy volume (occ (volume.restrict D) (rows I)) ≤ correctedEntropy D I := by
  rw [correctedEntropy_eq hD hS hDs hR hs hI]
  exact le_add_of_nonneg_right (mul_nonneg logTwo_pos.le
    (integral_nonneg fun _ => (transverse_height_bounds _).1))

/-- Fubini gives exactly the manuscript's area integral on the occupied set;
the proof checks absolute integrability even when horizontal lengths approach zero.
Coordinates here are (x,y), with y indexing the original rows. -/
theorem correctedEntropy_eq_area (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    correctedEntropy D I =
      ∫ z in {z : ℝ × ℝ | z.2 ∈ D ∧ z.1 ∈ I z.2},
        -Real.log (correctedLength (transverse D I z.1)) ∂(volume.prod volume) := by
  classical
  let A := transverse D I
  let E := {z : ℝ × ℝ | z.2 ∈ A z.1}
  let C := fun x => -Real.log (correctedLength (A x))
  let F := E.indicator (fun z => C z.1)
  have hE : MeasurableSet E := transverse_graph hD hI
  have hA (x : ℝ) : MeasurableSet (A x) := measurable_prodMk_left hE
  have hf (x : ℝ) : volume (A x) ≠ ⊤ :=
    measure_ne_top_of_subset (show A x ⊆ Ioo 0 S from fun _ hy => hDs hy.1) measure_Ioo_lt_top.ne
  obtain ⟨hm, hv⟩ := transverse_height_data hD hS hDs ⟨R, hR⟩ hs hI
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
    simp_rw [corrected_section, transverse_length hI]
    exact (transverse_entropy_integrable hs hI).add (hv.const_mul _)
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
  change correctedEntropy D I = ∫ z in E, C z.1 ∂(volume.prod volume)
  rw [← integral_indicator hE, integral_prod F hiF]
  apply integral_congr_ae
  filter_upwards with x
  change volume.real (A x) * C x = ∫ y, F (x,y)
  rw [hslice, integral_indicator (hA x), setIntegral_const, smul_eq_mul]

end JointEntropy

