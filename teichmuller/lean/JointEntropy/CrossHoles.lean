import JointEntropy.CrossLineDefs
import Mathlib.MeasureTheory.Integral.Prod

/-! min-coordinate.md §4, the Fubini identity in (9). An occupied point
above 1 passes every hole in the angular window. No upper bound on the
points of the track is needed; only its finite measure is used. -/
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Cross

variable {I : Set ℝ} {c : ℝ}

/-- Strict cuts partition the volume: the cut point has zero mass. -/
private theorem split_open {B : Set ℝ} (hf : volume B ≠ ⊤) (s : ℝ) :
    volume.real B = volume.real (B ∩ Iio s) + volume.real (B ∩ Ioi s) := by
  have he : B ∩ Ioi s =ᵐ[volume] B \ Iio s := by
    filter_upwards [Ioi_ae_eq_Ici (μ := volume) (a := s)] with x hx
    simp only [mem_inter_iff, hx, mem_sdiff, mem_Ici, mem_Iio, not_lt]
  rw [measureReal_congr he]
  exact (measureReal_inter_add_sdiff measurableSet_Iio hf).symm

theorem above_split (h : Track I) (hc : c ≤ 1) :
    volume.real (I ∩ Ioi c) = tailLen I c + volume.real (I ∩ Ioi 1) := by
  have he : I ∩ Ioi c ∩ Ioi 1 = I ∩ Ioi 1 := by
    rw [inter_assoc, inter_eq_self_of_subset_right (Ioi_subset_Ioi hc)]
  rw [split_open (measure_ne_top_of_subset inter_subset_left h.finite) 1, he, inter_assoc,
    Ioi_inter_Iio]
  rfl

theorem holes_int (h : Track I) (c : ℝ) :
    IntegrableOn (fun y => holes I (min y 1)) (I ∩ Ioi c) := by
  have hm : Monotone (fun y => holes I (min y 1)) := by
    intro x y hxy
    exact measureReal_mono (sdiff_subset_sdiff_left (Ioo_subset_Ioo_right (min_le_min hxy le_rfl)))
      (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  refine (integrableOn_const (C := (1:ℝ)) (measure_ne_top_of_subset inter_subset_left h.finite)).mono'
    hm.measurable.aestronglyMeasurable (.of_forall fun y => ?_)
  have hsub : Ioo (0:ℝ) (min y 1) \ I ⊆ Ioo 0 1 :=
    sdiff_subset.trans (Ioo_subset_Ioo_right (min_le_right _ _))
  rw [holes, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub measure_Ioo_lt_top.ne).trans (by norm_num [Real.volume_real_Ioo])

private theorem hole_increment {y : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hy : c < y) :
    holes I (min y 1) = holes I c + volume.real (Iio y ∩ (Ioo c 1 \ I)) := by
  have hmin : c ≤ min y 1 := le_min hy.le hc.2
  have hlo : (Ioo 0 (min y 1) \ I) ∩ Iio c = Ioo 0 c \ I := by
    ext w
    simp only [mem_inter_iff, mem_sdiff, mem_Ioo, mem_Iio]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.trans_le hmin⟩,h.2⟩,h.1.2⟩⟩
  have hhi : (Ioo 0 (min y 1) \ I) ∩ Ioi c = Iio y ∩ (Ioo c 1 \ I) := by
    ext w
    simp only [mem_inter_iff, mem_sdiff, mem_Ioo, mem_Iio, mem_Ioi, lt_min_iff]
    exact ⟨fun h => ⟨h.1.1.2.1,⟨h.2,h.1.1.2.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨hc.1.trans_lt h.2.1.1,h.1,h.2.1.2⟩,h.2.2⟩,h.2.1.1⟩⟩
  rw [holes, split_open (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne) c,
    hlo, hhi]
  rfl

theorem holes_swap (h : Track I) (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ y in I ∩ Ioi c, holes I (min y 1)) =
      volume.real (I ∩ Ioi c)*holes I c +
      ∫ w in Ioo c 1 \ I, (tailLen I w + volume.real (I ∩ Ioi 1)) := by
  let A := I ∩ Ioi c
  let B := Ioo c 1 \ I
  let F (y w : ℝ) := if w < y then (1:ℝ) else 0
  have hA : MeasurableSet A := h.meas.inter measurableSet_Ioi
  have hB : MeasurableSet B := measurableSet_Ioo.diff h.meas
  have hfA : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left h.finite
  have hfB : volume B ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfA.lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfB.lt_top⟩
  have hm : Measurable (uncurry F) :=
    measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hi : Integrable (uncurry F) ((volume.restrict A).prod (volume.restrict B)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
    simp only [uncurry, F]
    split <;> norm_num
  have hleft (y : ℝ) (hy : y ∈ A) :
      holes I (min y 1) = holes I c + ∫ w in B, F y w := by
    have he : F y = (Iio y).indicator (1 : ℝ → ℝ) := by
      ext w
      simp [F, indicator_apply]
    rw [he, integral_indicator_one measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio]
    exact hole_increment hc hy.2
  have hright (w : ℝ) (hw : w ∈ B) :
      (∫ y in A, F y w) = tailLen I w + volume.real (I ∩ Ioi 1) := by
    have he : (fun y => F y w) = (Ioi w).indicator (1 : ℝ → ℝ) := by
      ext y
      simp [F, indicator_apply]
    have hi' : Ioi w ∩ A = I ∩ Ioi w := by
      rw [inter_comm, show A = I ∩ Ioi c from rfl, inter_assoc,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hw.1.1.le)]
    rw [he, integral_indicator_one measurableSet_Ioi, measureReal_restrict_apply measurableSet_Ioi,
      hi', above_split h hw.1.2.le]
  have hi' : Integrable (fun y => ∫ w in B, F y w) (volume.restrict A) :=
    hi.integral_prod_left
  rw [setIntegral_congr_fun hA hleft, integral_add (integrable_const _) hi', setIntegral_const, smul_eq_mul, integral_integral_swap hi,
    setIntegral_congr_fun hB hright]

end JointEntropy.Cross
