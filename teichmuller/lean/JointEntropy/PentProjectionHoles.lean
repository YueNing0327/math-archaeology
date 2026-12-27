import JointEntropy.PentProjectionScalar

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Function
open scoped Classical
variable {I D : Set ℝ}

theorem gaps (h : Track I) :
    volume.real I + holes I 1 = 1 + volume.real (I ∩ Ioi 1) := by
  have h₀ := measureReal_inter_add_sdiff (μ := volume) (s := Ioo 0 1) h.meas measure_Ioo_lt_top.ne
  have h₁ := measureReal_inter_add_sdiff (t := Ioc 0 1) measurableSet_Ioc h.finite
  have hsub : I \ Ioc 0 1 = I ∩ Ioi 1 := by
    ext w
    exact ⟨fun hw => ⟨hw.1, not_le.mp (fun hle => hw.2 ⟨h.sub hw.1, hle⟩)⟩,
      fun hw => ⟨hw.1, fun hw' => hw.2.not_ge hw'.2⟩⟩
  have he : volume.real (I ∩ Ioo 0 1) = volume.real (I ∩ Ioc 0 1) :=
    measureReal_congr (Filter.EventuallyEqSet.rfl.inter Ioo_ae_eq_Ioc)
  rw [hsub, ← he] at h₁
  rw [inter_comm, Real.volume_real_Ioo_of_le zero_le_one] at h₀
  unfold holes
  linarith only [h₀,h₁]

def tails (I : Set ℝ) (u : ℝ) := volume.real (I ∩ Ioi u)

theorem tails_swap (h : Track I) (hd : Track D) :
    IntegrableOn (tails I) (Ioo 0 1 \ D) ∧
    IntegrableOn (fun y => holes D (min y 1)) I ∧
    (∫ u in Ioo 0 1 \ D, tails I u) = ∫ y in I, holes D (min y 1) := by
  let B := Ioo (0:ℝ) 1 \ D
  let F (y w : ℝ) := if w < y then (1:ℝ) else 0
  have hB : MeasurableSet B := measurableSet_Ioo.diff hd.meas
  have hfB : volume B ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.finite.lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfB.lt_top⟩
  have hm : Measurable (uncurry F) :=
    measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hi : Integrable (uncurry F) ((volume.restrict I).prod (volume.restrict B)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
    simp only [uncurry, F]
    split <;> norm_num
  have hleft : (fun y => ∫ w in B, F y w) = fun y => holes D (min y 1) := by
    funext y
    have he : F y = (Iio y).indicator (1 : ℝ → ℝ) := by
      ext w
      simp [F, indicator_apply]
    have heq : Iio y ∩ B = Ioo 0 (min y 1) \ D := by
      ext w
      simp only [B,mem_inter_iff, mem_sdiff, mem_Ioo, mem_Iio, lt_min_iff]
      tauto
    rw [he, integral_indicator_one measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,heq]
    rfl
  have hright : (fun w => ∫ y in I, F y w) = tails I := by
    funext w
    have he : (fun y => F y w) = (Ioi w).indicator (1 : ℝ → ℝ) := by
      ext y
      simp [F, indicator_apply]
    rw [he, integral_indicator_one measurableSet_Ioi, measureReal_restrict_apply measurableSet_Ioi,inter_comm]
    rfl
  rw [← hright,← hleft]
  exact ⟨hi.integral_prod_right,hi.integral_prod_left,(integral_integral_swap hi).symm⟩

def shift (D : Set ℝ) (y : ℝ) := Real.log ((volume.real D + holes D (min y 1))/volume.real D)

theorem shift_lower (hd : Track D) (y : ℝ) :
    holes D (min y 1) / (1 + tails D 1) ≤ shift D y := by
  have h : holes D (min y 1) ≤ holes D 1 :=
    measureReal_mono (sdiff_subset_sdiff_left (Ioo_subset_Ioo_right (min_le_right _ _)))
      (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  have hn : 0 ≤ holes D (min y 1) := measureReal_nonneg
  have hp := hd.pos
  have hs : 0 < volume.real D + holes D (min y 1) := by positivity
  unfold shift tails
  rw [← gaps hd]
  refine (div_le_div_of_nonneg_left hn hs (add_le_add le_rfl h)).trans ?_
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hs hp))
  rw [inv_div, one_sub_div hs.ne']
  simp

theorem rank_bill (hx : 0 < x) {A B : Set (Fin m)} (ha : nz A) (hb : nz B) (hs : A ⊆ B) :
    (∫ u in Ioo 0 1 \ stretch x B, tails (stretch x A) u) / (1 + tails (stretch x B) 1) ≤
      ∑ j ∈ A.toFinset, wid m x * Real.log (rank B j/frac B) := by
  have hd := stretch_track hx hb
  obtain ⟨_,hi,he⟩ := tails_swap (stretch_track hx ha) hd
  have hu : stretch x A = ⋃ j ∈ A.toFinset, tile x j := by
    ext w
    simp [mem_stretch]
  have hsub (j : Fin m) (hj : j ∈ A.toFinset) : tile x j ⊆ stretch x A :=
    fun _ hy => mem_stretch.mpr ⟨j,A.mem_toFinset.mp hj,hy⟩
  have hdj : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint (tile x) :=
    fun _ _ _ _ h => tile_disjoint x h
  rw [he,hu,integral_biUnion_finset _ (fun j _ => tile_meas x j) hdj
    (fun j hj => hi.mono_set (hsub j hj)),Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  let c := Real.log (rank B j / frac B)
  have hf : volume (tile x j) ≠ ⊤ := measure_ne_top_of_subset (hsub j hj) (stretch_finite hx A)
  have h := setIntegral_mono_on ((hi.mono_set (hsub j hj)).div_const (1 + tails (stretch x B) 1))
    (integrableOn_const (C := c) hf) (tile_meas x j) (fun y hy => by
      refine (shift_lower hd y).trans ?_
      unfold shift c
      rw [stretch_volume hx]
      have hpos := div_pos (show 0 < frac B from hb) hx
      have hn : 0 ≤ holes (stretch x B) (min y 1) := measureReal_nonneg
      refine Real.log_le_log (div_pos (add_pos_of_pos_of_nonneg hpos hn) hpos) ?_
      exact (div_le_div_of_nonneg_right (rank_lower hx (hs (A.mem_toFinset.mp hj)) hy) hpos.le).trans_eq
        (div_div_div_cancel_right₀ hx.ne' _ _))
  rw [integral_div,setIntegral_const,smul_eq_mul,tile_volume hx] at h
  exact h

end JointEntropy.Grid.PentProjection
