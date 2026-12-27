import JointEntropy.GridDefs
import JointEntropy.GridStrip
import JointEntropy.GridAdjacent

/-! Unit-interval prefix displacement at arbitrary nonnegative directional
prices. Both inputs are compared at actual minimizing cuts. Ordered cuts
can be assigned to the intersection and union without leaving [0,1]. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid

private theorem candidate_linear {A : Set ℝ} (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (s c d : ℝ) :
    c * volume.real (A \ Ioo 0 s) + d * volume.real (Ioo 0 s \ A) =
      c * volume.real A + d * volume.real (Ioo 0 s) - (c+d) * volume.real (A ∩ Ioo 0 s) := by
  have h₁ := measureReal_inter_add_sdiff (measurableSet_Ioo (a := 0) (b := s)) hfa
  have h₂ := measureReal_inter_add_sdiff (s := Ioo 0 s) (μ := volume) hA measure_Ioo_lt_top.ne
  rw [inter_comm] at h₂
  linarith only [congrArg (fun r : ℝ => c*r) h₁, congrArg (fun r : ℝ => d*r) h₂]

private theorem minFee_uncross {A B : Set ℝ} {s t c d : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hsa : A ⊆ Ioo 0 1) (hsb : B ⊆ Ioo 0 1)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) (hcd : 0 ≤ c+d) :
    minFee (A ∪ B) c d + minFee (A ∩ B) c d ≤
      (c * volume.real (A \ Ioo 0 s) + d * volume.real (Ioo 0 s \ A)) +
      (c * volume.real (B \ Ioo 0 t) + d * volume.real (Ioo 0 t \ B)) := by
  have hfa := measure_ne_top_of_subset hsa (measure_Ioo_lt_top (μ := volume)).ne
  have hfb := measure_ne_top_of_subset hsb (measure_Ioo_lt_top (μ := volume)).ne
  have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hst
  have hu : (A ∩ Ioo 0 s) ∪ (B ∩ Ioo 0 t) ⊆ (A ∪ B) ∩ Ioo 0 t := by
    rintro x (h | h)
    · exact ⟨Or.inl h.1, hsub h.2⟩
    · exact ⟨Or.inr h.1, h.2⟩
  have hi : (A ∩ Ioo 0 s) ∩ (B ∩ Ioo 0 t) = (A ∩ B) ∩ Ioo 0 s := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩, ⟨h.1.2,hsub h.2⟩⟩⟩
  have he := measureReal_union_add_inter (s := A ∩ Ioo 0 s)
    (hB.inter (measurableSet_Ioo (a := 0) (b := t)))
    (measure_ne_top_of_subset inter_subset_left hfa) (measure_ne_top_of_subset inter_subset_left hfb)
  rw [hi] at he
  have hlen := measureReal_union_add_inter hB hfa hfb
  have hfu := (measure_union_lt_top (lt_top_iff_ne_top.mpr hfa) (lt_top_iff_ne_top.mpr hfb)).ne
  have hfi := measure_ne_top_of_subset (inter_subset_left (t := B)) hfa
  have hov : volume.real (A ∩ Ioo 0 s) + volume.real (B ∩ Ioo 0 t) ≤
      volume.real ((A ∪ B) ∩ Ioo 0 t) + volume.real ((A ∩ B) ∩ Ioo 0 s) := by
    rw [← he]
    exact add_le_add_left (measureReal_mono hu (measure_ne_top_of_subset inter_subset_left hfu)) _
  refine (add_le_add (minFee_le (hA.union hB) (union_subset hsa hsb) c d ht)
    (minFee_le (hA.inter hB) (inter_subset_left.trans hsa) c d hs)).trans ?_
  rw [candidate_linear (hA.union hB) hfu, candidate_linear (hA.inter hB) hfi,
    candidate_linear hA hfa, candidate_linear hB hfb]
  linarith only [mul_le_mul_of_nonneg_left hov hcd, congrArg (fun r : ℝ => c*r) hlen]

/-- This also covers measurable lines not coming from a grid. -/
theorem minFee_submod {A B : Set ℝ} {c d : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hsa : A ⊆ Ioo 0 1) (hsb : B ⊆ Ioo 0 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    minFee (A ∪ B) c d + minFee (A ∩ B) c d ≤ minFee A c d + minFee B c d := by
  obtain ⟨s, hs, hs'⟩ := minFee_attained hA hsa c d
  obtain ⟨t, ht, ht'⟩ := minFee_attained hB hsb c d
  rcases le_total s t with h | h
  · rw [hs',ht']
    exact minFee_uncross hA hB hsa hsb hs ht h (add_nonneg hc hd)
  · rw [union_comm, inter_comm, add_comm (minFee A c d), hs', ht']
    exact minFee_uncross hB hA hsb hsa ht hs h (add_nonneg hc hd)

variable {m : ℕ} {p : ℝ}

theorem grid_fee_submod (A B : Set (Fin m)) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    minFee (strip (A ∪ B)) c d + minFee (strip (A ∩ B)) c d ≤
      minFee (strip A) c d + minFee (strip B) c d := by
  rw [strip_union, strip_inter]
  exact minFee_submod (strip_measurable A) (strip_measurable B) (strip_sub A) (strip_sub B) hc hd

/-- Integrating against the positive tent density preserves both
two-term comparisons. This uses genuine integrability, not the fallback
value of the integral. -/
private theorem premium_compare (hp : 1 < p) (A B C D : Set (Fin m))
    (hc : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      minFee (strip A) c d + minFee (strip B) c d ≤
      minFee (strip C) c d + minFee (strip D) c d) :
    premium p A + premium p B ≤ premium p C + premium p D := by
  have hi (V : Set (Fin m)) := minFee_density_integrable hp (strip_measurable V) (strip_sub V)
  unfold IntegrableOn at hi
  unfold premium
  rw [← integral_add (hi A) (hi B), ← integral_add (hi C) (hi D)]
  refine integral_mono_ae ((hi A).add (hi B)) ((hi C).add (hi D)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simpa only [add_mul] using
    mul_le_mul_of_nonneg_right (hc (1-s) s (sub_nonneg.mpr hs.2.le) hs.1.le)
      (tentDensity_nonneg hp (Ioo_subset_Icc_self hs))

theorem premium_submod (hp : 1 < p) (A B : Set (Fin m)) :
    premium p (A ∪ B) + premium p (A ∩ B) ≤ premium p A + premium p B :=
  premium_compare hp _ _ _ _ fun _ _ hc hd => grid_fee_submod A B hc hd

/-- The actual normal-direction premium satisfies the combinatorial line
law, for every exponent p > 1 and also the empty grid. -/
theorem premium_law (hp : 1 < p) (m : ℕ) : LineLaw (m := m) (premium p) where
  submod := premium_submod hp
  adjacent A a b hab ha hb := by
    rw [two_mul]
    refine premium_compare hp _ _ _ _ ?_
    intro c d hc hd
    simpa only [two_mul] using grid_fee_adjacent A a b hab ha hb hc hd

end JointEntropy.Grid

