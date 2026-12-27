import JointEntropy.AdaptiveDefs
import JointEntropy.KernelLevel

/-! Depth uses the physical heights v, independent of the cutoff selected
later and independently on each line. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ}

theorem depth_integrable (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) :
    IntegrableOn (fun t => frac (line (onTop E v t) k x)) (Ioi (0:ℝ)) := by
  let := (⟨x⟩ : Nonempty (Cell d m))
  obtain ⟨y, hy⟩ := Finite.exists_max v
  let q (t : ℝ) := frac (line (onTop E v t) k x)
  have hm : Antitone q := by
    intro a t hat
    have hsub : line (onTop E v t) k x ⊆ line (onTop E v a) k x :=
      fun _ h => ⟨h.1, hat.trans_lt h.2⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)
  have hi : Integrable ((Ioo 0 (v y)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  change Integrable q (volume.restrict (Ioi (0:ℝ)))
  refine hi.restrict.mono_nonneg hm.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (frac_mem _).1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rcases lt_or_ge t (v y) with h | h
  · rw [indicator_of_mem (show t ∈ Ioo 0 (v y) from ⟨ht, h⟩)]
    exact (frac_mem _).2
  · have hempty : line (onTop E v t) k x = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hj => (hy (update x k j)).trans h |>.not_gt hj.2
    rw [indicator_of_notMem (show t ∉ Ioo 0 (v y) from fun h' => h.not_gt h'.2)]
    simp [q, hempty, frac]

theorem sum_depth [NeZero m] (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (hv : ∀ x, 0 ≤ v x) (k : Fin d) :
    (∑ x, depth E v k x) = blockVolume E v := by
  have h := (level_width E v hv k).2
  rw [integral_finsetSum _ (fun x _ => depth_integrable E v k x)] at h
  exact h

end JointEntropy.Grid.Adaptive
