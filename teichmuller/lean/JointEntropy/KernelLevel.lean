import JointEntropy.KernelCosts

/-! Level accounting with the original physical heights. The strict
upper level t < v and its complement v ≤ t partition every line,
including at heights carrying atoms. -/
noncomputable section
namespace JointEntropy.Grid
open MeasureTheory Set Function
open scoped Classical
variable {d m : ℕ}

theorem width_split (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d)
    (x : Cell d m) (t : ℝ) :
    frac (line E k x) - frac (line (pool E v t) k x) = frac (line (onTop E v t) k x) := by
  have hsub : line (pool E v t) k x ⊆ line E k x := fun _ hi => hi.1
  have hd : line E k x \ line (pool E v t) k x = line (onTop E v t) k x := by
    ext j
    simp only [line, onTop, pool, mem_sdiff, mem_ofPred_eq]
    grind
  have h := ncard_sdiff_add_ncard_of_subset hsub
  rw [hd] at h
  unfold frac
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, h]

/-- An antitone level fraction is measurable. After the maximum height
the bill vanishes; on the remaining finite interval use continuity in
the fraction. This argument never divides an inequality by a zero width. -/
theorem level_bill_integrable {p : ℝ} (hp : 1 < p) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) :
    IntegrableOn (levelBill p E v k x) (Ioi (0:ℝ)) := by
  let := (⟨x⟩ : Nonempty (Cell d m))
  obtain ⟨y, hy⟩ := Finite.exists_max v
  let b := frac (line E k x)
  let g (u : ℝ) := b * kernel p (u/b)
  let q (t : ℝ) := frac (line (onTop E v t) k x)
  have hm : Antitone q := by
    intro a t hat
    have hsub : line (onTop E v t) k x ⊆ line (onTop E v a) k x :=
      fun _ h => ⟨h.1, hat.trans_lt h.2⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)
  have hg : Continuous g := by
    have hp0 : 0 ≤ p := zero_le_one.trans hp.le
    have hc : Continuous (fun u : ℝ => 1 - u/b) := continuous_const.sub (continuous_id'.div_const b)
    exact continuous_const.mul ((continuous_const.mul hc).mul
      (continuous_const.sub (hc.rpow_const (fun _ => .inr hp0))))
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
    simp [q, hempty, frac, g, kernel]

/-- Summing all densities before integrating accounts for exactly one
copy of each occupied cell, not m copies of its physical height. -/
theorem level_width [NeZero m] (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (hv : ∀ x, 0 ≤ v x) (k : Fin d) :
    IntegrableOn (fun t => ∑ x, frac (line (onTop E v t) k x)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), ∑ x, frac (line (onTop E v t) k x)) = blockVolume E v := by
  let H (x : Cell d m) := (Iio (v x)).indicator (fun _ => E.indicator (fun _ => (1:ℝ)) x)
  have he (t : ℝ) : (∑ x, frac (line (onTop E v t) k x)) = ∑ x, H x t := by
    have h := sum_line_density (onTop E v t) k (fun _ => (1:ℝ))
    simp only [mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases ht : t < v x <;> simp [onTop, H, indicator_apply, ht]
  have hi (x : Cell d m) (_ : x ∈ (Finset.univ : Finset (Cell d m))) :
      Integrable (H x) (volume.restrict (Ioi (0:ℝ))) := by
    change IntegrableOn (H x) (Ioi (0:ℝ))
    unfold H
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
      inter_comm, Ioi_inter_Iio]
    exact integrableOn_const measure_Ioo_lt_top.ne
  simp_rw [he]
  refine ⟨integrable_finsetSum Finset.univ hi, ?_⟩
  rw [integral_finsetSum Finset.univ hi, blockVolume, weightSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold H
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (hv x), sub_zero]
  by_cases hx : x ∈ E <;> simp [hx]

end JointEntropy.Grid
