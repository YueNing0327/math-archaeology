import JointEntropy.MinAxisPlaneDefs
import JointEntropy.MinAxisVisible

/-! Undo the normalization on each y-tile. The opposite wall uses
y < x for a draw and x ≤ z for a deposit, so the same convention
is retained even on overlapping cell indices. -/
namespace JointEntropy.Grid.MinAxis
open Set MeasureTheory Quart Ramp
open scoped Classical

variable {m : ℕ} {x : ℝ}

private theorem tile_scale (hx : 0 < x) (i : Fin m) (f : ℝ → ℝ) :
    x^2*(∫ y in tile x i, f y) = ∫ u in segment i, x*f (u/x) := by
  have h : dilation x (tile x i) = segment i := by
    ext y
    simp only [tile, dilation, mem_ofPred_eq, div_inv_eq_mul, div_mul_cancel₀ _ hx.ne']
  rw [integral_const_mul, ← h, integral_resize hx, sq, mul_assoc]

theorem deposit_scale (hx : 0 < x) (i : Fin m) :
    x^2*(∫ z in tile x i, escrow z) = deposit x i := by
  rw [tile_scale hx, deposit]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  simp only [escrow, one_le_div hx]
  split <;> field_simp
  ring

private theorem draw_scale (hx : 0 < x) (j : Fin m) :
    x^2*(∫ y in tile x j, gift y) = draw x j := by
  rw [tile_scale hx, draw]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  simp only [gift, div_lt_one hx]
  split <;> field_simp
  ring

private theorem visible_scale (hx : 0 < x) (j i : Fin m) :
    x^2*(∫ y in tile x j, visible x i y) = ∫ u in segment j, width i (min x u) := by
  rw [tile_scale hx]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [visible, tile_cut hx, mul_div_cancel₀ _ hx.ne', mul_min_of_nonneg _ _ hx.le,
    mul_one, mul_div_cancel₀ _ hx.ne']

private theorem tile_compact_bound (hx : 0 < x) (j : Fin m) :
    tile x j ⊆ Icc (0:ℝ) x⁻¹ := fun _ hy =>
  ⟨(tile_sub hx j hy).le, ((div_lt_one (inv_pos.mpr hx)).mp (segment_sub j hy).2).le⟩

private theorem gift_int (hx : 0 < x) (J : Rows m) (j : Fin m) :
    IntegrableOn (fun y => if bad (J j) then gift y else 0) (tile x j) := by
  by_cases h : bad (J j)
  · simp only [ite_eq_left h]
    have he : gift = (Iio 1).indicator (fun y : ℝ => 1-0.71*y) := by
      ext y
      simp only [gift, indicator_apply, mem_Iio]
    rw [he]
    have hc : Continuous (fun y : ℝ => 1-0.71*y) := by fun_prop
    exact (hc.integrableOn_Icc.mono_set (tile_compact_bound hx j)).integrable.indicator
      measurableSet_Iio
  · simp only [ite_eq_right h]
    exact integrableOn_zero

private theorem finance_int (hx : 0 < x) (I : Rows m) (j i : Fin m) (v : ℝ) :
    IntegrableOn (fun y => finance x I j i y v) (tile x j) := by
  have hv : Continuous (visible x i) := by
    have he : visible x i = fun y => width i (x*min 1 y)/x := funext fun _ => tile_cut hx i _
    rw [he]
    exact ((width_continuous i).comp (continuous_const.mul (continuous_const.min continuous_id'))).div_const _
  unfold finance
  by_cases h : j ∈ I i
  · simp only [ite_eq_left h]
    exact (hv.mul continuous_const).integrableOn_Icc.mono_set (tile_compact_bound hx j)
  · simp only [ite_eq_right h]
    exact integrableOn_zero

theorem debit_int (hx : 0 < x) (I J : Rows m) (j : Fin m) (R : Fin m → ℝ) :
    IntegrableOn (fun y => debit x I J j y R) (tile x j) :=
  (gift_int hx J j).add (integrable_finsetSum _ fun i _ => finance_int hx I j i (R i))

private theorem debit_tile (hx : 0 < x) (I J : Rows m) (j : Fin m) (R : Fin m → ℝ) :
    x^2*(∫ y in tile x j, debit x I J j y R) =
      (poor J).indicator (draw x) j + ∑ i, if j ∈ I i then
        R i * ∫ y in segment j, width i (min x y) else 0 := by
  have hf (i : Fin m) (_ : i ∈ Finset.univ) := (finance_int hx I j i (R i)).integrable
  unfold debit
  rw [integral_add (gift_int hx J j).integrable (integrable_finsetSum _ hf),
    integral_finsetSum _ hf, mul_add, Finset.mul_sum]
  congr 1
  · have hj : j ∈ poor J ↔ bad (J j) := Iff.rfl
    by_cases h : bad (J j)
    · simp only [ite_eq_left h, indicator_of_mem (hj.mpr h), draw_scale hx]
    · simp only [ite_eq_right h, indicator_of_notMem (mt hj.mp h), integral_zero, mul_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : j ∈ I i
    · simp only [finance, ite_eq_left hi, integral_mul_const, ← mul_assoc, visible_scale hx]
      exact mul_comm _ _
    · simp only [finance, ite_eq_right hi, integral_zero, mul_zero]

theorem debit_sum (hx : 0 < x) (I J : Rows m) (R : Fin m → Fin m → ℝ) :
    x^2*(∑ j, ∫ y in tile x j, debit x I J j y (R j)) = served x J + used x I R := by
  rw [Finset.mul_sum]
  simp_rw [debit_tile hx I J]
  rw [Finset.sum_add_distrib, served, used]
  congr 1
  simpa only [Set.coe_toFinset] using
    Finset.sum_indicator_subset (draw x) (Finset.subset_univ (poor J).toFinset)

end JointEntropy.Grid.MinAxis
