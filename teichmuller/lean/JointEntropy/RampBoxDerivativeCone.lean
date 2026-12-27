import JointEntropy.RampDefs
import JointEntropy.ConePartition

/-!
Disintegrate a clipped grid cell by its largest coordinate. The cone
partition is independent of the clipping parameter. Ties are null, so
intersections of the moving faces do not get counted twice.
-/

open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ}

private theorem clip_meas (x : Cell d m) (t : ℝ) : MeasurableSet (productBox x t) :=
  MeasurableSet.univ_pi fun j => (segment_measurable (x j)).inter measurableSet_Ioo

private theorem clip_int (x : Cell d m) (t : ℝ) {g : Pt d → ℝ} (hg : Continuous g) :
    IntegrableOn g (productBox x t) := by
  apply (unit_integrable hg).mono_set
  exact fun _ hy j hj => segment_sub (x j) (hy j hj).1

private theorem cone_section (x : Cell (d+1) m) (k : Fin (d+1)) (s r : ℝ) (u : Pt d) :
    (k.insertNth r u : Pt (d+1)) ∈ cone 1 k ∩ productBox x s ↔
      r ∈ span (x k) s ∧ u ∈ productBox (fun j => x (k.succAbove j)) r := by
  have hbox : (k.insertNth r u : Pt (d+1)) ∈ productBox x s ↔
      r ∈ span (x k) s ∧ ∀ j, u j ∈ span (x (k.succAbove j)) s := by
    rw [productBox, mem_univ_pi, Fin.forall_iff_succAbove k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hcone : (k.insertNth r u : Pt (d+1)) ∈ cone 1 k ↔ ∀ j, |u j| < |r| := by
    change (∀ i, i ≠ k → _) ↔ _
    rw [Fin.forall_iff_succAbove k]
    simp only [ne_eq, not_true_eq_false, false_implies, true_and, k.succAbove_ne,
      not_false_eq_true, forall_const, scaleAt, Pi.one_apply, div_one,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [mem_inter_iff, hbox, hcone, productBox, mem_univ_pi]
  constructor
  · rintro ⟨hmax, hr, hrest⟩
    refine ⟨hr, fun j => ⟨(hrest j).1, (hrest j).2.1, ?_⟩⟩
    simpa only [abs_of_pos hr.2.1, abs_of_pos (hrest j).2.1] using hmax j
  · rintro ⟨hr, hrest⟩
    refine ⟨fun j => ?_, hr, fun j => ⟨(hrest j).1, (hrest j).2.1,
      (hrest j).2.2.trans hr.2.2⟩⟩
    rw [abs_of_pos hr.2.1, abs_of_pos (hrest j).2.1]
    exact (hrest j).2.2

private theorem split_axis (k : Fin (d+1)) {f : Pt (d+1) → ℝ} (hf : Integrable f) :
    (∫ y, f y) = ∫ r : ℝ, ∫ u : Pt d, f (k.insertNth r u) := by
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun _ => volume) k).symm _
  exact (hmp.integral_comp' f).symm.trans (integral_prod _ (hmp.integrable_comp_of_integrable hf))

private theorem cone_integral (x : Cell (d+1) m) (k : Fin (d+1)) (s : ℝ)
    {g : Pt (d+1) → ℝ} (hg : Continuous g) :
    (∫ y in cone 1 k ∩ productBox x s, g y) =
      ∫ r in span (x k) s, ∫ u in productBox (fun j => x (k.succAbove j)) r,
        g (k.insertNth r u) := by
  classical
  have hm := (cone_isOpen 1 k).measurableSet.inter (clip_meas x s)
  have hi := ((clip_int x s hg).mono_set (inter_subset_right (s := cone 1 k))).integrable_indicator hm
  have hspan : MeasurableSet (span (x k) s) :=
    (segment_measurable _).inter measurableSet_Ioo
  rw [← integral_indicator hm, split_axis k hi, ← integral_indicator hspan]
  refine integral_congr_ae (.of_forall fun r => ?_)
  by_cases hr : r ∈ span (x k) s
  · rw [indicator_of_mem hr, ← integral_indicator (clip_meas _ _)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [indicator_apply, cone_section, hr, true_and]
  · rw [indicator_of_notMem hr]
    simp only [indicator_apply, cone_section, hr, false_and, ite_false, integral_zero]

/-- Exact sum of one-dimensional primitives with moving cross-sections.
The inner box is clipped at the running radius r, not the final radius s. -/
theorem box_slice_integral (x : Cell (d+1) m) (s : ℝ) {g : Pt (d+1) → ℝ}
    (hg : Continuous g) :
    (∫ y in productBox x s, g y) =
      ∑ k : Fin (d+1), ∫ r in span (x k) s,
        ∫ u in productBox (fun j => x (k.succAbove j)) r, g (k.insertNth r u) := by
  have h := integral_iUnion (fun k : Fin (d+1) => (cone_isOpen 1 k).measurableSet)
    (cone_disjoint 1) (clip_int x s hg).integrable.integrableOn
  have hcover := cone_cover_ae (s := (1 : Pt (d+1))) (fun _ => zero_lt_one)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae hcover), tsum_fintype] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Measure.restrict_restrict (cone_isOpen _ _).measurableSet]
  exact cone_integral x k s hg

end JointEntropy.Grid.Ramp
