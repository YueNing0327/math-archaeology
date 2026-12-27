import JointEntropy.RampDefs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Upper right tangents with finitely many exceptions

A local majorant transfers its right slope bound to the original function.
Use a constant barrier on a closed subinterval starting strictly inside
each regular piece, then pass to its left endpoint by continuity. Splitting
at an exceptional time never requires a tangent at that time.
-/

open Set Filter
open scoped Topology

namespace JointEntropy.Grid.Ramp

variable {F : ℝ → ℝ} {a b : ℝ}

private lemma jet_right_bound (h : Jet F a 0) (r : ℝ) (hr : 0 < r) :
    ∃ᶠ t in 𝓝[>] a, slope F a t < r := by
  obtain ⟨G, v, hd, hv, he, hmaj⟩ := h
  have hm : ∀ᶠ t in 𝓝[>] a, F t ≤ G t :=
    hmaj.filter_mono (nhdsWithin_mono a Ioi_subset_Ici_self)
  have hs := hd.liminf_right_slope_le (hv.trans_lt hr)
  apply (hs.and_eventually (hm.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] a, t ∈ Ioi a))).mono
  rintro t ⟨ht, hle, hgt⟩
  refine lt_of_le_of_lt ?_ ht
  rw [slope_def_field, slope_def_field, he]
  exact div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) (sub_nonneg.mpr hgt.le)

/-- No exceptional times in the open interval; neither endpoint needs a jet. -/
private lemma regular_piece (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (h : ∀ t ∈ Ioo a b, Jet F t 0) : F b ≤ F a := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have ht : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
    (hc a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT hab] with u hu
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (hc.mono (Icc_subset_Icc_left hu.1.le)) (B := fun _ => F u) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun x _ => (hasDerivAt_const x (F u)).hasDerivWithinAt)
    ?_ (right_mem_Icc.mpr hu.2)
  intro t ht'
  exact jet_right_bound (h t ⟨hu.1.trans_le ht'.1, ht'.2⟩)

private lemma finite_pieces (hab : a ≤ b) (hc : ContinuousOn F (Icc a b)) (s : Finset ℝ)
    (h : ∀ t ∈ Ioo a b, t ∉ s → Jet F t 0) : F b ≤ F a := by
  induction s using Finset.induction_on generalizing a b with
  | empty => exact regular_piece hab hc fun t ht => h t ht (Finset.notMem_empty t)
  | @insert u s _ ih =>
    by_cases hu : u ∈ Ioo a b
    · apply le_trans (b := F u)
      · refine ih hu.2.le (hc.mono (Icc_subset_Icc_left hu.1.le)) ?_
        intro t ht hs
        exact h t ⟨hu.1.trans ht.1, ht.2⟩
          (by rw [Finset.mem_insert]; exact not_or.mpr ⟨ht.1.ne', hs⟩)
      · refine ih hu.1.le (hc.mono (Icc_subset_Icc_right hu.2.le)) ?_
        intro t ht hs
        exact h t ⟨ht.1, ht.2.trans hu.2⟩
          (by rw [Finset.mem_insert]; exact not_or.mpr ⟨ht.2.ne, hs⟩)
    refine ih hab hc ?_
    intro t ht hs
    exact h t ht (by rw [Finset.mem_insert]; exact not_or.mpr ⟨fun he => hu (he ▸ ht), hs⟩)

/-- Finite grid knots and height thresholds need only continuity. -/
theorem jet_mono (hc : ContinuousOn F (Icc 0 1)) (s : Finset ℝ)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ s → Jet F t 0) : AntitoneOn F (Icc 0 1) := by
  intro x hx y hy hxy
  refine finite_pieces hxy (hc.mono (Icc_subset_Icc hx.1 hy.2)) s ?_
  intro t ht
  exact h t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩

end JointEntropy.Grid.Ramp
