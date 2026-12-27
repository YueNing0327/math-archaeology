import JointEntropy.NarrowRampDefs
import JointEntropy.PairDelta

/-! Displacement of a strip clipped by a growing cube. The infimum
need not have a selected minimizer: each candidate for the larger
cut gives a candidate for the smaller cut by clipping the prefix. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Narrow.Ramp
open JointEntropy.Grid.Ramp (cut len)

variable {m : ℕ} {s t : ℝ}

private def feePlan : Pairing.Plan := ⟨1/6, 0, 0, by norm_num, le_rfl, le_rfl⟩

private theorem cut_meas (A : Set (Fin m)) (t : ℝ) : MeasurableSet (cut A t) :=
  (strip_measurable A).inter measurableSet_Ioo

private theorem cut_fin (A : Set (Fin m)) (t : ℝ) : volume (cut A t) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne

private theorem pen_inf (A : Set (Fin m)) (t : ℝ) :
    penalty A t = ⨅ r : Ici (0:ℝ), pairFeeAt (1/6) (cut A t) (Ioo 0 r.val) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [penalty, fee, height, mul_div_cancel₀ _ (by positivity : 2*Real.log 2 ≠ 0)]
  rfl

private theorem pen_test (A : Set (Fin m)) (t : ℝ) (r : Ici (0:ℝ)) :
    penalty A t ≤ pairFeeAt (1/6) (cut A t) (Ioo 0 r.val) := by
  rw [pen_inf]
  refine ciInf_le ⟨0, ?_⟩ r
  rintro _ ⟨z,rfl⟩
  exact add_nonneg (mul_nonneg (Real.log_pos (by norm_num)).le measureReal_nonneg)
    (mul_nonneg (by norm_num) measureReal_nonneg)

theorem penalty_nonneg (A : Set (Fin m)) (t : ℝ) : 0 ≤ penalty A t :=
  (Pairing.delta_valid feePlan (cut_meas A t) (cut_fin A t)).1

theorem penalty_le_len (A : Set (Fin m)) (t : ℝ) :
    penalty A t ≤ Real.log 2 * len A t :=
  (Pairing.delta_valid feePlan (cut_meas A t) (cut_fin A t)).2

theorem penalty_bounds (A : Set (Fin m)) (ht : 0 ≤ t) :
    0 ≤ penalty A t ∧ penalty A t ≤ Real.log 2 * len A t ∧
      penalty A t ≤ (1/6) * (t-len A t) := by
  refine ⟨penalty_nonneg A t, penalty_le_len A t, (pen_test A t ⟨t,ht⟩).trans_eq ?_⟩
  have hs : cut A t ⊆ Ioo 0 t := inter_subset_right
  simp only [pairFeeAt, sdiff_eq_empty.mpr hs, measureReal_empty, mul_zero, zero_add,
    measureReal_sdiff hs (cut_meas A t) measure_Ioo_lt_top.ne,
    Real.volume_real_Ioo, sub_zero, max_eq_left ht, len]

theorem penalty_mono (A : Set (Fin m)) : Monotone (penalty A) := by
  intro s t hst
  rcases le_total s 0 with hs | hs
  · refine (penalty_le_len A s).trans ?_
    simpa [len, cut, Ioo_eq_empty_of_le hs] using penalty_nonneg A t
  rw [pen_inf A t]
  refine le_ciInf fun r => (pen_test A s ⟨min s r.val, le_min hs r.property⟩).trans ?_
  have h₁ : cut A s \ Ioo 0 (min s r.val) ⊆ cut A t \ Ioo 0 r.val := by
    rintro x ⟨⟨hA,hx⟩,hne⟩
    exact ⟨⟨hA, Ioo_subset_Ioo_right hst hx⟩, fun hr => hne ⟨hx.1,lt_min hx.2 hr.2⟩⟩
  have h₂ : Ioo 0 (min s r.val) \ cut A s ⊆ Ioo 0 r.val \ cut A t := by
    rintro x ⟨⟨hx,hxr⟩,hne⟩
    obtain ⟨hxs, hxr'⟩ := lt_min_iff.mp hxr
    exact ⟨⟨hx,hxr'⟩, fun ht => hne ⟨ht.1,hx,hxs⟩⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_left (measureReal_mono h₁
      (measure_ne_top_of_subset sdiff_subset (cut_fin A t))) (Real.log_pos (by norm_num)).le)
    (mul_le_mul_of_nonneg_left (measureReal_mono h₂
      (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)) (by norm_num))

theorem penalty_diff_len (A : Set (Fin m)) (hst : s ≤ t) :
    penalty A t - penalty A s ≤ Real.log 2 * (len A t - len A s) := by
  have hsub : cut A s ⊆ cut A t :=
    inter_subset_inter_right _ (Ioo_subset_Ioo_right hst)
  have h := Pairing.delta_diff feePlan (cut_meas A t) (cut_meas A s) (cut_fin A t) (cut_fin A s)
  rw [sdiff_eq_empty.mpr hsub, measureReal_empty, mul_zero, add_zero,
    measureReal_sdiff hsub (cut_meas A s) (cut_fin A t)] at h
  exact h

theorem penalty_diff (A : Set (Fin m)) (hst : s ≤ t) :
    penalty A t - penalty A s ≤ Real.log 2 * (t-s) := by
  have hsub : cut A s ⊆ cut A t :=
    inter_subset_inter_right _ (Ioo_subset_Ioo_right hst)
  have hcut : cut A t \ cut A s ⊆ Ico s t := by
    rintro x ⟨⟨hA,hx⟩,hne⟩
    exact ⟨le_of_not_gt (fun h => hne ⟨hA,hx.1,h⟩),hx.2⟩
  refine (penalty_diff_len A hst).trans (mul_le_mul_of_nonneg_left ?_
    (Real.log_pos (by norm_num)).le)
  have h := measureReal_mono hcut (measure_Ico_lt_top (μ := volume)).ne
  rw [measureReal_sdiff hsub (cut_meas A s) (cut_fin A t), Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hst)] at h
  exact h

theorem penalty_lipschitz (A : Set (Fin m)) :
    LipschitzWith ⟨Real.log 2, (Real.log_pos (by norm_num)).le⟩ (penalty A) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hdist {x y : ℝ} (hxy : x ≤ y) :
      dist (penalty A y) (penalty A x) ≤ Real.log 2 * dist y x := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (penalty_mono A hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact penalty_diff A hxy
  rcases le_total t s with h | h
  · exact hdist h
  · rw [dist_comm, dist_comm s t]
    exact hdist h

theorem penalty_continuous (A : Set (Fin m)) : Continuous (penalty A) :=
  (penalty_lipschitz A).continuous

end JointEntropy.Grid.Narrow.Ramp



