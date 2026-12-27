import JointEntropy.FeeDefs

/-!
# Measurable almost-minimizing transverse prefixes

Round an arbitrary near-minimizing prefix up to a rational cut and then
clip to the ambient window. The lost part of a column cannot increase;
the extra part increases by at most the rounding error. Enumerating
these countably many tests now gives a measurable choice by first success.
-/

noncomputable section
open MeasureTheory Set
namespace JointEntropy

private def clippedCut (S : ℝ) (q : ℚ) : ℝ := min S (max 0 (q:ℝ))

private theorem prefix_fee_inf (A : Set ℝ) :
    fee A = ⨅ s : Ici (0:ℝ), pairFee A (Ioo 0 s.val) := by
  have hc : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  unfold fee height
  rw [mul_div_cancel₀ _ hc.ne']
  rfl

private theorem clip_fee_le {A : Set ℝ} {S t : ℝ} (hA : A ⊆ Ioo 0 S)
    {q : ℚ} (ht : 0 ≤ t) (hq : t < (q:ℝ)) :
    pairFee A (Ioo 0 (clippedCut S q)) ≤
      pairFee A (Ioo 0 t) + (1/6:ℝ) * ((q:ℝ)-t) := by
  have hclip : clippedCut S q = min S (q:ℝ) := by
    rw [clippedCut, max_eq_right (ht.trans hq.le)]
  rw [hclip]
  have ha : A \ Ioo 0 (min S (q:ℝ)) ⊆ A \ Ioo 0 t := by
    intro y hy
    exact ⟨hy.1, fun h => hy.2 ⟨h.1, lt_min (hA hy.1).2 (h.2.trans hq)⟩⟩
  have hb : Ioo 0 (min S (q:ℝ)) \ A ⊆ (Ioo 0 t \ A) ∪ Ico t (q:ℝ) := by
    intro y hy
    rcases lt_or_ge y t with h | h
    · exact Or.inl ⟨⟨hy.1.1, h⟩, hy.2⟩
    · exact Or.inr ⟨h, hy.1.2.trans_le (min_le_right _ _)⟩
  have hfa : volume (A \ Ioo 0 t) ≠ ⊤ := measure_ne_top_of_subset (sdiff_subset.trans hA) (measure_Ioo_lt_top (μ := volume)).ne
  have hfb : volume ((Ioo 0 t \ A) ∪ Ico t (q:ℝ)) ≠ ⊤ :=
    (measure_union_lt_top (lt_of_le_of_lt (measure_mono sdiff_subset) measure_Ioo_lt_top)
      measure_Ico_lt_top).ne
  have h₁ := measureReal_mono ha hfa
  have h₂ := (measureReal_mono hb hfb).trans (measureReal_union_le _ _)
  rw [Real.volume_real_Ico_of_le hq.le] at h₂
  unfold pairFee
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

private theorem exists_clipped {A : Set ℝ} {S ε : ℝ} (hA : A ⊆ Ioo 0 S) (hε : 0 < ε) :
    ∃ q : ℚ, pairFee A (Ioo 0 (clippedCut S q)) ≤ fee A + ε := by
  let cost (s : Ici (0:ℝ)) := pairFee A (Ioo 0 s.val)
  have hinf : sInf (range cost) < fee A + ε/2 := by
    rw [prefix_fee_inf]
    exact lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := exists_lt_of_csInf_lt (range_nonempty cost) hinf
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right s.val hε)
  refine ⟨q, (clip_fee_le hA s.property hq).trans ?_⟩
  dsimp only [cost] at h
  linarith only [h, hq', hε]

private theorem fixed_cut_measurable {I : ℝ → Set ℝ}
    (hg : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (s : ℝ) :
    Measurable (fun x => pairFee (slice I x) (Ioo 0 s)) := by
  have ht : MeasurableSet {z : ℝ × ℝ | z.2 ∈ slice I z.1} := measurable_swap hg
  have hu : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo 0 s} := measurable_snd measurableSet_Ioo
  have h₁ : Measurable (fun x => volume.real (slice I x \ Ioo 0 s)) :=
    (measurable_measure_prodMk_left (ν := volume) (ht.diff hu)).ennreal_toReal
  have h₂ : Measurable (fun x => volume.real (Ioo 0 s \ slice I x)) :=
    (measurable_measure_prodMk_left (ν := volume) (hu.diff ht)).ennreal_toReal
  exact (measurable_const.mul h₁).add (measurable_const.mul h₂)

/-- A single measurable family of prefixes with pointwise error ε inside
the column window and zero error outside. No minimizer is assumed. -/
theorem select_prefix {I : ℝ → Set ℝ} {R S ε : ℝ}
    (_hR : 0 ≤ R) (hS : 0 ≤ S) (hi : ∀ y, I y ⊆ Ioo 0 R)
    (hsup : ∀ y, y ∉ Ioo 0 S → I y = ∅)
    (hg : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hε : 0 < ε) :
    ∃ s : ℝ → ℝ, Measurable s ∧ (∀ x, s x ∈ Icc (0:ℝ) S) ∧
    ∀ x, pairFee (slice I x) (slice (cutFamily R s) x) ≤
      fee (slice I x) + (Ioo (0:ℝ) R).indicator (fun _ => ε) x := by
  classical
  have ht : MeasurableSet {z : ℝ × ℝ | z.2 ∈ slice I z.1} := measurable_swap hg
  have hs (x : ℝ) : slice I x ⊆ Ioo 0 S := by
    intro y hy
    by_contra hn
    change x ∈ I y at hy
    rw [hsup y hn] at hy
    exact hy
  have hm : Measurable (fun x => fee (slice I x)) := by
    have he := row_height hS hs ht (by norm_num : (0:ℝ) ≤ 1/6)
    have hr := (rate_bounds (d := 1/6) ⟨le_rfl, by norm_num⟩).1
    simp_rw [fee, he]
    exact measurable_const.mul
      (initialHeight_measurable hr (rows_measurable ht) (fun x => rowIndicator_mem (slice I x)))
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let f (n : ℕ) := clippedCut S (q n)
  let P (x : ℝ) (n : ℕ) := pairFee (slice I x) (Ioo 0 (f n)) ≤ fee (slice I x) + ε
  have hP (x : ℝ) : ∃ n, P x n := by
    obtain ⟨r, hr⟩ := exists_clipped (hs x) hε
    obtain ⟨n, rfl⟩ := hq r
    exact ⟨n, hr⟩
  have hmeas (n : ℕ) : MeasurableSet {x | P x n} :=
    measurableSet_le (fixed_cut_measurable hg (f n)) (hm.add measurable_const)
  let s (x : ℝ) := f (Nat.find (hP x))
  refine ⟨s, (measurable_of_countable f).comp (measurable_find hP hmeas), ?_, ?_⟩
  · intro x
    exact ⟨le_min hS (le_max_left _ _), min_le_left _ _⟩
  intro x
  by_cases hx : x ∈ Ioo 0 R
  · have hcut : slice (cutFamily R s) x = Ioo 0 (s x) := by
      ext y
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [hcut, indicator_of_mem hx]
    exact Nat.find_spec (hP x)
  · have hi0 : slice I x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hx (hi y hy)
    have hc0 : slice (cutFamily R s) x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.1
    rw [hi0, hc0, indicator_of_notMem hx]
    have hn : 0 ≤ fee ∅ := by
      rw [prefix_fee_inf]
      exact le_ciInf fun _ => add_nonneg
        (mul_nonneg (Real.log_pos (by norm_num)).le measureReal_nonneg)
        (mul_nonneg (by norm_num) measureReal_nonneg)
    simpa [pairFee] using hn

end JointEntropy
