import JointEntropy.PairDefs

/-! The actual displacement fee for arbitrary measurable finite sections.
The two candidate prefixes form a chain: taking their larger and smaller
members does not require a choice of minimizer. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Pairing

variable {A B : Set ℝ}

private theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable (P : Plan)

private theorem delta_inf (A : Set ℝ) :
    feeAt P.d A = ⨅ s : Ici (0:ℝ), pairFeeAt P.d A (Ioo 0 s.val) := by
  have hp : 0 < 2 * Real.log 2 := mul_pos (by norm_num) log_pos
  unfold feeAt height
  rw [mul_div_cancel₀ _ hp.ne']
  rfl

private theorem delta_test (A : Set ℝ) (s : Ici (0:ℝ)) :
    feeAt P.d A ≤ pairFeeAt P.d A (Ioo 0 s.val) := by
  rw [delta_inf]
  refine ciInf_le ⟨0, ?_⟩ s
  rintro _ ⟨t, rfl⟩
  exact add_nonneg (mul_nonneg log_pos.le measureReal_nonneg)
    (mul_nonneg P.hd.1 measureReal_nonneg)

theorem delta_valid (_hA : MeasurableSet A) (_hfa : volume A ≠ ⊤) :
    Valid (volume.real A) (feeAt P.d A) := by
  constructor
  · rw [delta_inf]
    exact le_ciInf fun _ => add_nonneg (mul_nonneg log_pos.le measureReal_nonneg)
      (mul_nonneg P.hd.1 measureReal_nonneg)
  · simpa [pairFeeAt] using delta_test P A ⟨0, mem_Ici.mpr le_rfl⟩

/-- Compare the two infima by testing the same prefix on each row. -/
theorem delta_diff (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A ≠ ⊤) (hfb : volume B ≠ ⊤) :
    feeAt P.d A - feeAt P.d B ≤ Real.log 2 * volume.real (A \ B) + P.d * volume.real (B \ A) := by
  have h := prefixHeight_sub_le (show 0 ≤ rate P.d from
    div_nonneg P.hd.1 (mul_nonneg (by norm_num) log_pos.le)) initialRow_integrable initialRow_mem
    (rowIndicator_integrable hA hfa) (rowIndicator_integrable hB hfb)
    (rowIndicator_mem A) (rowIndicator_mem B)
  rw [integral_diffCost_indicator hA hB hfa hfb] at h
  unfold feeAt height
  rw [displacement_div_eq_prefixHeight hA hfa log_pos,
    displacement_div_eq_prefixHeight hB hfb log_pos, ← mul_sub]
  have hc := log_pos
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.log 2)).trans_eq ?_
  unfold rate
  field_simp

/-- Equal-length inclusions are included, without dividing by zero. -/
theorem delta_step (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : volume B ≠ ⊤) (hs : A ⊆ B) :
    ∃ a, Step P a ∧ feeAt P.d B = feeAt P.d A + a*(volume.real B - volume.real A) := by
  have hfa := measure_ne_top_of_subset hs hf
  have h₁ := delta_diff P hA hB hfa hf
  have h₂ := delta_diff P hB hA hf hfa
  rw [sdiff_eq_empty.mpr hs, measureReal_empty, measureReal_sdiff hs hA hf] at h₁ h₂
  have hd := sub_nonneg.mpr (measureReal_mono hs hf)
  rcases hd.eq_or_lt with hd | hd
  · simp only [← hd, mul_zero, add_zero] at h₁ h₂
    exact ⟨0, ⟨neg_nonpos.mpr P.hd.1, log_pos.le⟩, by linarith only [h₁, h₂]⟩
  · refine ⟨(feeAt P.d B - feeAt P.d A)/(volume.real B - volume.real A), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hd]
      linarith only [h₁]
    · rw [div_le_iff₀ hd]
      linarith only [h₂]
    · rw [div_mul_cancel₀ _ hd.ne']
      ring

private theorem fee_linear (hA : MeasurableSet A) (hfa : volume A ≠ ⊤) (s : ℝ) :
    pairFeeAt P.d A (Ioo 0 s) =
      Real.log 2 * volume.real A + P.d * volume.real (Ioo 0 s) -
      (Real.log 2 + P.d) * volume.real (A ∩ Ioo 0 s) := by
  have h₁ := measureReal_inter_add_sdiff (measurableSet_Ioo (a := 0) (b := s)) hfa
  have h₂ := measureReal_inter_add_sdiff (s := Ioo 0 s) (μ := volume) hA measure_Ioo_lt_top.ne
  rw [inter_comm] at h₂
  unfold pairFeeAt
  linarith only [congrArg (fun r : ℝ => P.d * r) h₂, congrArg (fun r : ℝ => Real.log 2 * r) h₁]

/-- When s ≤ t, the candidate for the union is t and that for the
intersection is s. Uncrossing increases the combined overlap. -/
private theorem delta_uncross (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A ≠ ⊤) (hfb : volume B ≠ ⊤)
    {s t : Ici (0:ℝ)} (hst : s.val ≤ t.val) :
    feeAt P.d (A ∪ B) + feeAt P.d (A ∩ B) ≤
      pairFeeAt P.d A (Ioo 0 s.val) + pairFeeAt P.d B (Ioo 0 t.val) := by
  have hsub : Ioo 0 s.val ⊆ Ioo 0 t.val := Ioo_subset_Ioo_right hst
  have hu : (A ∩ Ioo 0 s.val) ∪ (B ∩ Ioo 0 t.val) ⊆ (A ∪ B) ∩ Ioo 0 t.val := by
    rintro x (h | h)
    · exact ⟨Or.inl h.1, hsub h.2⟩
    · exact ⟨Or.inr h.1, h.2⟩
  have hi : (A ∩ Ioo 0 s.val) ∩ (B ∩ Ioo 0 t.val) = (A ∩ B) ∩ Ioo 0 s.val := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩, ⟨h.1.2,hsub h.2⟩⟩⟩
  have he := measureReal_union_add_inter (s := A ∩ Ioo 0 s.val)
    (hB.inter (measurableSet_Ioo (a := 0) (b := t.val)))
    (measure_ne_top_of_subset inter_subset_left hfa) (measure_ne_top_of_subset inter_subset_left hfb)
  rw [hi] at he
  have hlen := measureReal_union_add_inter hB hfa hfb
  have hfu := (measure_union_lt_top (lt_top_iff_ne_top.mpr hfa) (lt_top_iff_ne_top.mpr hfb)).ne
  have hfi := measure_ne_top_of_subset (inter_subset_left (t := B)) hfa
  have hov : volume.real (A ∩ Ioo 0 s.val) + volume.real (B ∩ Ioo 0 t.val) ≤
      volume.real ((A ∪ B) ∩ Ioo 0 t.val) + volume.real ((A ∩ B) ∩ Ioo 0 s.val) := by
    rw [← he]
    exact add_le_add_left (measureReal_mono hu (measure_ne_top_of_subset inter_subset_left hfu)) _
  refine (add_le_add (delta_test P _ t) (delta_test P _ s)).trans ?_
  rw [fee_linear P (hA.union hB) hfu, fee_linear P (hA.inter hB) hfi,
    fee_linear P hA hfa, fee_linear P hB hfb]
  have hpos : 0 ≤ Real.log 2 + P.d := add_nonneg log_pos.le P.hd.1
  linarith only [mul_le_mul_of_nonneg_left hov hpos, congrArg (fun r : ℝ => Real.log 2 * r) hlen]

theorem delta_submod (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A ≠ ⊤) (hfb : volume B ≠ ⊤) :
    feeAt P.d (A ∪ B) + feeAt P.d (A ∩ B) ≤ feeAt P.d A + feeAt P.d B := by
  rw [← sub_le_iff_le_add', delta_inf P B]
  refine le_ciInf fun t => ?_
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, delta_inf P A]
  refine le_ciInf fun s => ?_
  rw [sub_le_iff_le_add]
  rcases le_total s.val t.val with h | h
  · exact delta_uncross P hA hB hfa hfb h
  · rw [union_comm, inter_comm, add_comm (pairFeeAt _ _ _)]
    exact delta_uncross P hB hA hfb hfa h

/-- The prefix with the same length as A controls the one-sided mass
moved by compression. This does not assert that this prefix minimizes the fee. -/
theorem moved {P : Plan} (hd : 0 < P.d) (hA : MeasurableSet A) (hfa : volume A ≠ ⊤) :
    volume.real (A \ Ioo 0 (volume.real A)) ≤
      min (volume.real A) (2 * Real.log 2 / P.d * height P.d A) := by
  refine le_min (measureReal_mono sdiff_subset hfa) ?_
  let l := volume.real A
  have hequal : volume.real (A \ Ioo 0 l) = volume.real (Ioo 0 l \ A) := by
    have h₁ := measureReal_inter_add_sdiff (measurableSet_Ioo (a := 0) (b := l)) hfa
    have h₂ := measureReal_inter_add_sdiff (s := Ioo 0 l) (μ := volume) hA measure_Ioo_lt_top.ne
    have hl : 0 ≤ l := measureReal_nonneg
    rw [inter_comm, Real.volume_real_Ioo, sub_zero, max_eq_left hl] at h₂
    exact add_left_cancel (h₁.trans h₂.symm)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  change volume.real (A \ Ioo 0 l) * P.d ≤ feeAt P.d A
  rw [delta_inf]
  refine le_ciInf fun s => ?_
  unfold pairFeeAt
  rcases le_total s.val l with h | h
  · have hsub : A \ Ioo 0 l ⊆ A \ Ioo 0 s.val :=
      sdiff_subset_sdiff_right (Ioo_subset_Ioo_right h)
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg P.hd.1 measureReal_nonneg)
    rw [mul_comm]
    exact mul_le_mul (by linarith only [Real.log_two_gt_d9, P.hd.2])
      (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hfa))
      measureReal_nonneg log_pos.le
  · have hsub : Ioo 0 l \ A ⊆ Ioo 0 s.val \ A :=
      sdiff_subset_sdiff_left (Ioo_subset_Ioo_right h)
    rw [hequal, mul_comm]
    refine le_add_of_nonneg_of_le (mul_nonneg log_pos.le measureReal_nonneg) ?_
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne))
      hd.le

end JointEntropy.Pairing



