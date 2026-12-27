import JointEntropy.FirstDefs
import Mathlib.MeasureTheory.Measure.Sub

/-! Top fractions of a probability law.  An atom at the cut is shared
between the two measures; no atomlessness or external tie-breaking order
is required. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {f : Y → ℝ} {t : ℝ}

private theorem sup_measure_le {ι : Type*} {s : ι → Set Y} {S : Set Y} {a : ℝ}
    (ha : 0 ≤ a) (he : δ S = ⨆ i, δ (s i)) (h : ∀ i, δ.real (s i) ≤ a) :
    δ.real S ≤ a := by
  apply ENNReal.toReal_le_of_le_ofReal ha
  rw [he]
  refine iSup_le fun i => ?_
  simpa only [ofReal_measureReal (measure_ne_top δ (s i))] using ENNReal.ofReal_le_ofReal (h i)

/-- Find a threshold enclosing the target mass between its open and closed tails. -/
theorem top_threshold (δ : Measure Y) [IsProbabilityMeasure δ] (hm : Measurable f)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, δ.real {y | c < f y} ≤ t ∧ t ≤ δ.real {y | c ≤ f y} := by
  let U (r : ℝ) := {y | r < f y}
  let L (r : ℝ) := {y | f y ≤ r}
  have hU : Antitone U := fun _ _ h _ hy => h.trans_lt hy
  have hL : Monotone L := fun _ _ h _ hy => le_trans hy h
  have comp (r : ℝ) : δ.real (L r) = 1 - δ.real (U r) := by
    rw [show L r = (U r)ᶜ by ext; simp [U, L],
      probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)]
  let K := {r : ℝ | t < δ.real (U r)}
  have hn : K.Nonempty := by
    by_contra h
    have hu : (⋃ i, U i) = univ := by
      ext y
      simp [U, exists_lt]
    have hb := sup_measure_le (δ := δ) ht.1.le hU.measure_iUnion
      (fun i => le_of_not_gt (fun hi => h ⟨i, hi⟩))
    rw [hu, probReal_univ] at hb
    exact ht.2.not_ge hb
  have hb : BddAbove K := by
    have hx : ∃ r, t ≥ δ.real (U r) := by
      by_contra! h
      have hu : (⋃ i, L i) = univ := by
        ext y
        simp [L]
        exact ⟨f y, le_rfl⟩
      have hu' := sup_measure_le (δ := δ) (sub_nonneg.mpr ht.2.le) hL.measure_iUnion
        (fun i => by rw [comp]; exact sub_le_sub_left (h i).le _)
      rw [hu, probReal_univ] at hu'
      linarith [ht.1]
    obtain ⟨r, hr⟩ := hx
    exact ⟨r, fun x hx => le_of_not_ge (fun h => (not_lt.mpr
      ((measureReal_mono (μ := δ) (hU h)).trans hr)) hx)⟩
  let c := sSup K
  refine ⟨c, ?_, ?_⟩
  · have hu : (⋃ i : Ioi c, U i) = U c := by
      ext y
      rw [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => (show c < i.val from i.property).trans (show i.val < f y from hi), fun hy =>
        let ⟨z, hz, hz'⟩ := exists_between (show c < f y from hy)
        ⟨⟨z,hz⟩, hz'⟩⟩
    have h : Antitone (fun i : Ioi c => U i) := fun _ _ hij => hU hij
    change δ.real (U c) ≤ t
    rw [← hu]
    exact sup_measure_le ht.1.le h.measure_iUnion fun i =>
      le_of_not_gt (fun hi => i.property.not_ge (le_csSup hb (show i.val ∈ K from hi)))
  · have hl : (⋃ i : Iio c, L i) = {y | c ≤ f y}ᶜ := by
      ext y
      rw [mem_iUnion, mem_compl_iff, mem_ofPred, not_le]
      exact ⟨fun ⟨i, hi⟩ => lt_of_le_of_lt hi i.property, fun hy => ⟨⟨f y, hy⟩, le_refl (f y)⟩⟩
    have h : Monotone (fun i : Iio c => L i) := fun _ _ hij => hL hij
    have hu : δ.real (⋃ i : Iio c, L i) ≤ 1-t := by
      refine sup_measure_le (sub_nonneg.mpr ht.2.le) h.measure_iUnion fun i => ?_
      obtain ⟨r, hr, hir⟩ := exists_lt_of_lt_csSup hn i.property
      rw [comp]
      exact sub_le_sub_left (le_trans (le_of_lt hr) (measureReal_mono (hU hir.le))) _
    rw [hl, probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)] at hu
    linarith only [hu]

private theorem mix_between {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) (ha : μ.real univ ≤ t) (hb : t ≤ ν.real univ) :
    ∃ m : Measure Y, μ ≤ m ∧ m ≤ ν ∧ m.real univ = t := by
  rcases ha.eq_or_lt with he | ha'
  · exact ⟨μ, le_rfl, h, he⟩
  let w := (t - μ.real univ)/(ν.real univ - μ.real univ)
  have hd : 0 < ν.real univ - μ.real univ := sub_pos.mpr (ha'.trans_le hb)
  have h0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr ha) hd.le
  have h1 : w ≤ 1 := (div_le_one hd).mpr (sub_le_sub hb le_rfl)
  let a := ENNReal.ofReal (1-w)
  let b := ENNReal.ofReal w
  have hab : a+b = 1 := by
    unfold a b
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]
  have hs (c : ℝ≥0∞) : c • μ ≤ c • ν := by
    intro S
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_right (h S) _
  have heq (m : Measure Y) : a • m + b • m = m := by rw [← add_smul, hab, one_smul]
  refine ⟨a • μ + b • ν, ?_, ?_, ?_⟩
  · exact (heq μ).symm.le.trans (add_le_add le_rfl (hs b))
  · exact (add_le_add (hs a) le_rfl).trans (heq ν).le
  · have hf (c : ℝ) (m : Measure Y) [IsFiniteMeasure m] :
        (ENNReal.ofReal c • m) univ ≠ ∞ := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    unfold a b
    rw [measureReal_add_apply (hf _ _) (hf _ _), measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    have hwt : w * (ν.real univ - μ.real univ) = t - μ.real univ := div_mul_cancel₀ _ hd.ne'
    linarith only [hwt]

private theorem normalize_law {μ : Measure Y} [IsFiniteMeasure μ] {a : ℝ}
    (ha : 0 < a) (hm : μ.real univ = a) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ENNReal.ofReal a • ν = μ := by
  have hn : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have he : μ univ = ENNReal.ofReal a := by rw [← hm, ofReal_measureReal]
  refine ⟨(ENNReal.ofReal a)⁻¹ • μ, ⟨?_⟩, ?_⟩
  · rw [smul_apply, smul_eq_mul, he, ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]
  · rw [smul_smul, ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top, one_smul]

/-- Take the top t fraction of the height law. Both pieces use their own
probability normalizations. Their convex combination is the original law,
and the unnormalized top tail is the original tail clipped at t. -/
theorem top_split (δ : Measure Y) [IsProbabilityMeasure δ] (hm : Measurable f)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ α β : Measure Y, IsProbabilityMeasure α ∧ IsProbabilityMeasure β ∧
      δ = ENNReal.ofReal t • α + ENNReal.ofReal (1-t) • β ∧
      (∀ r : ℝ, t*level α f r = min t (level δ f r)) := by
  obtain ⟨c, hlt, hle⟩ := top_threshold δ hm ht
  let U := {y | c < f y}
  let V := {y | c ≤ f y}
  have hU : MeasurableSet U := measurableSet_lt measurable_const hm
  have hV : MeasurableSet V := measurableSet_le measurable_const hm
  have hsub : U ⊆ V := fun y h => (show c < f y from h).le
  obtain ⟨m, hmU, hmV, ht'⟩ := mix_between (t := t)
    (Measure.restrict_mono hsub (le_refl δ))
    (by rw [measureReal_restrict_apply_univ]; exact hlt)
    (by rw [measureReal_restrict_apply_univ]; exact hle)
  have hmd := hmV.trans Measure.restrict_le_self
  have hfin := isFiniteMeasure_of_le δ hmd
  have hsubm : m + (δ - m) = δ := by rw [add_comm, Measure.sub_add_cancel_of_le hmd]
  have hmt : (δ-m).real univ = 1-t := by
    have h := congrArg (fun ν : Measure Y => ν.real univ) hsubm
    simp only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), ht', probReal_univ] at h
    linarith only [h]
  obtain ⟨α, hα, heα⟩ := normalize_law ht.1 ht'
  obtain ⟨β, hβ, heβ⟩ := normalize_law (sub_pos.mpr ht.2) hmt
  refine ⟨α, β, hα, hβ, by rw [heα, heβ, hsubm], ?_⟩
  intro r
  let S := {y | r < f y}
  have hscale : t * level α f r = m.real S := by
    rw [← heα, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ht.1.le]
    rfl
  rw [hscale, level]
  change m.real S = min t (δ.real S)
  have hle' : m.real S ≤ δ.real S := ENNReal.toReal_mono (measure_ne_top _ _) (hmd S)
  have hle'' : m.real S ≤ t := ht' ▸ measureReal_mono (μ := m) (subset_univ S)
  refine le_antisymm (le_min hle'' hle') ?_
  rcases le_or_gt c r with hr | hr
  · have hs : S ⊆ U := fun y h => hr.trans_lt (show r < f y from h)
    have hu : (δ.restrict U).real S ≤ m.real S :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hmU S)
    rw [measureReal_restrict_apply' hU, inter_eq_self_of_subset_left hs] at hu
    exact (min_le_right _ _).trans hu
  · have hs : V ⊆ S := fun y h => hr.trans_le (show c ≤ f y from h)
    have hn : m Sᶜ = 0 := by
      apply nonpos_iff_eq_zero.mp
      refine (hmV Sᶜ).trans ?_
      rw [Measure.restrict_apply' hV, show Sᶜ ∩ V = ∅ by
        exact eq_empty_iff_forall_notMem.mpr (fun _ h => h.1 (hs h.2)), measure_empty]
    have h := measureReal_add_measureReal_compl (μ := m) (measurableSet_lt measurable_const hm : MeasurableSet S)
    rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hn, add_zero, ht'] at h
    exact (min_le_left _ _).trans_eq h.symm

end JointEntropy
