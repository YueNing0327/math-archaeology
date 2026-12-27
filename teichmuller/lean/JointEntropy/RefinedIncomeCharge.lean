import JointEntropy.RefinedDefs

/-! A continuous majorant vanishing at zero has a finite integral along
every grid line; no nonzero-width hypothesis is required. -/
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Refined

theorem charge_integrable {d m : ℕ} {K : ℝ → ℝ} (hk : Continuous K) (h0 : K 0 = 0)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :
    let b := frac (line E k x)
    IntegrableOn (fun t => b*K (frac (line (onTop E v t) k x)/b)) (Ioi (0:ℝ)) := by
  intro b
  let := (⟨x⟩ : Nonempty (Cell d m))
  obtain ⟨y, hy⟩ := Finite.exists_max v
  let g (u : ℝ) := b * K (u/b)
  let q (t : ℝ) := frac (line (onTop E v t) k x)
  have hm : Antitone q := by
    intro a t hat
    have hsub : line (onTop E v t) k x ⊆ line (onTop E v a) k x :=
      fun _ h => ⟨h.1, hat.trans_lt h.2⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)
  have hg : Continuous g := continuous_const.mul (hk.comp (continuous_id'.div_const b))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable ((Ioo 0 (v y)).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  change Integrable (fun t => g (q t)) (volume.restrict (Ioi (0:ℝ)))
  refine hi.restrict.mono' (hg.measurable.comp hm.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rcases lt_or_ge t (v y) with h | h
  · rw [indicator_of_mem (show t ∈ Ioo 0 (v y) from ⟨ht, h⟩)]
    exact hC _ (frac_mem _)
  · have hempty : line (onTop E v t) k x = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hj => (hy (update x k j)).trans h |>.not_gt hj.2
    rw [indicator_of_notMem (show t ∉ Ioo 0 (v y) from fun h' => h.not_gt h'.2)]
    simp [q, hempty, frac, g, h0]

end JointEntropy.Grid.Refined
