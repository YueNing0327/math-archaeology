import JointEntropy.CutDefs

/-! Convergence of the upper-corner model on equal grids. The field g
is integrated exactly on each open box. Only u is replaced by a point value. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
namespace JointEntropy.Grid

variable {d m : ℕ}

theorem topPoint_mem (x : Cell d m) : topPoint x ∈ Icc (0:Pt d) 1 := by
  constructor
  · intro j
    change 0 ≤ (((x j).val:ℝ)+1) / m
    positivity
  · intro j
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (x j).isLt)
    change (((x j).val:ℝ)+1) / m ≤ 1
    apply (div_le_one hm).mpr
    exact_mod_cast (x j).isLt

theorem box_mem {x : Cell d m} {y : Pt d} (hy : y ∈ box x) :
    y ∈ Icc (0:Pt d) 1 :=
  unit_sub d (box_sub_unit x hy)

theorem topPoint_dist {x : Cell d m} {y : Pt d} (hy : y ∈ box x) :
    dist (topPoint x) y ≤ 1/(m:ℝ) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  obtain ⟨hl,hu⟩ := hy j (mem_univ j)
  change (((x j).val:ℝ)+1)/m > y j at hu
  rw [Pi.sub_apply, topPoint, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.le), add_div]
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; gcongr)

theorem sum_box_integral (m : ℕ) [NeZero m] {f : Pt d → ℝ} (hf : Continuous f) :
    (∑ x : Cell d m, ∫ y in box x, f y) = ∫ y in unit d, f y := by
  have h := region_box_integral (univ : Set (Cell d m))
    ((unit_integrable hf).mono_set (region_sub _))
  have hfin : ∀ [Fintype ↥(univ : Set (Cell d m))],
      (univ : Set (Cell d m)).toFinset = Finset.univ := by
    intro _
    ext
    simp
  simp only [hfin] at h
  exact h.symm.trans (setIntegral_congr_set region_univ)

theorem sum_box_volume (d m : ℕ) [NeZero m] :
    (∑ x : Cell d m, volume.real (box x)) = 1 := by
  have h := sum_box_integral (d := d) m (continuous_const (y := (1:ℝ)))
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, unit_volume,
    ENNReal.toReal_one] at h
  exact h

theorem sum_box_error (m : ℕ) [NeZero m] {f : Pt d → ℝ} (hf : Continuous f)
    {S : Cell d m → ℝ} {e : ℝ}
    (he : ∀ x, |S x - ∫ y in box x, f y| ≤ e * volume.real (box x)) :
    |(∑ x, S x) - ∫ y in unit d, f y| ≤ e := by
  rw [← sum_box_integral m hf, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun x _ => he x)).trans_eq ?_)
  rw [← Finset.mul_sum, sum_box_volume, mul_one]

theorem cellPay_tendsto {g u : Pt d → ℝ} (hg : Continuous g) (hu : Continuous u) :
    Tendsto (fun m : ℕ => cellPay g (fun x : Cell d m => u (topPoint x)))
      atTop (𝓝 (∫ y in unit d, g y * u y)) := by
  have hk := isCompact_Icc (a := (0:Pt d)) (b := 1)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hu.continuousOn) (ε/2/M) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ] with m hm hd
  have : NeZero m := NeZero.of_pos hm
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (sum_box_error (f := fun y => g y * u y) (S := fun x : Cell d m =>
    (∫ y in box x, g y) * u (topPoint x)) m (hg.mul hu) ?_) (half_lt_self hε)
  intro x
  have hgi : Integrable g (volume.restrict (box x)) :=
    (unit_integrable hg).mono_set (box_sub_unit x)
  have hgui : Integrable (fun y => g y * u y) (volume.restrict (box x)) :=
    (unit_integrable (hg.mul hu)).mono_set (box_sub_unit x)
  rw [← integral_mul_const, ← integral_sub (hgi.mul_const _) hgui, ← Real.norm_eq_abs]
  have hvol : volume (box x) < ⊤ :=
    (measure_mono (box_sub_unit x)).trans_lt (by rw [unit_volume]; simp)
  apply norm_setIntegral_le_of_norm_le_const hvol
  intro y hy
  have hdiff := hmod _ (topPoint_mem x) _ (box_mem hy) ((topPoint_dist hy).trans_lt hd)
  rw [dist_eq_norm] at hdiff
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul ((hC y (box_mem hy)).trans (le_max_left C 1)) hdiff.le
    (norm_nonneg _) hM.le).trans_eq ?_
  exact mul_div_cancel₀ _ hM.ne'

end JointEntropy.Grid

