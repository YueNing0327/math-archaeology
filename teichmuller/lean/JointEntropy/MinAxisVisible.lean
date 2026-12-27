import JointEntropy.MinAxisDefs2
import JointEntropy.MinAxisTile

/-! The share of each normalized tile in the minimum-coordinate sector.
All cuts are genuine open intervals, including cuts inside a tile. -/
namespace JointEntropy.Grid.MinAxis
open MeasureTheory Set Quart Ramp
open scoped Classical

variable {m : ℕ} {x y : ℝ} {i : Fin m} {X : Set (Fin m)}

theorem tile_cut (hx : 0 < x) (i : Fin m) (v : ℝ) :
    volume.real (tile x i ∩ Ioo 0 v) = width i (x*v)/x := by
  have he : Ioo 0 v = dilation x⁻¹ (Ioo 0 (x*v)) := by
    rw [dilate_prefix (inv_pos.mpr hx), inv_mul_cancel_left₀ hx.ne']
  rw [he]
  change volume.real (dilation x⁻¹ (span i (x*v))) = _
  rw [dilate_volume (inv_pos.mpr hx), width, div_eq_inv_mul]

theorem visible_nonneg (x : ℝ) (i : Fin m) (y : ℝ) : 0 ≤ visible x i y :=
  measureReal_nonneg

theorem visible_le (hx : 0 < x) (i : Fin m) (y : ℝ) : visible x i y ≤ wid m x := by
  rw [visible, ← tile_volume hx i]
  refine measureReal_mono inter_subset_left ?_
  rw [tile, dilate_ennreal (inv_pos.mpr hx)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne

theorem visible_mono (x : ℝ) (i : Fin m) : Monotone (visible x i) := by
  intro v w hvw
  exact measureReal_mono
    (inter_subset_inter (Subset.refl _) (Ioo_subset_Ioo_right (min_le_min_left _ hvw)))
    (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)

theorem visible_sum (hx : 0 < x) (X : Set (Fin m)) (hy : 0 < y) :
    (∑ i ∈ X.toFinset, visible x i y) ≤ min (nlen x X) (min 1 y) := by
  refine le_min ?_ ?_
  · rw [nlen_sum]
    exact Finset.sum_le_sum fun i _ => visible_le hx i y
  · let T := fun i : Fin m => tile x i ∩ Ioo 0 (min 1 y)
    have hd : (↑X.toFinset : Set (Fin m)).PairwiseDisjoint T :=
      fun _ _ _ _ hij => (tile_disjoint x hij).mono inter_subset_left inter_subset_left
    have hsub : (⋃ i ∈ X.toFinset, T i) ⊆ Ioo 0 (min 1 y) :=
      iUnion₂_subset fun _ _ => inter_subset_right
    have h := measureReal_mono (μ := volume) hsub measure_Ioo_lt_top.ne
    rw [measureReal_biUnion_finset hd (fun i _ => (tile_meas x i).inter measurableSet_Ioo)
      (fun _ _ => measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne),
      Real.volume_real_Ioo_of_le (le_min zero_le_one hy.le), sub_zero] at h
    exact h

theorem visible_full (hx : 0 < x) (hi : i ∈ X) (h : IsLowerSet X)
    (hy : nlen x X ≤ min 1 y) : visible x i y = wid m x := by
  have hinc : Finset.Iic i ⊆ X.toFinset :=
    fun _ hj => mem_toFinset.mpr (h (Finset.mem_Iic.mp hj) hi)
  have hcard : i.val + 1 ≤ X.ncard := by
    rw [← Fin.card_Iic, ncard_eq_toFinset_card']
    exact Finset.card_le_card hinc
  have hedge : ((i.val:ℝ)+1)/m ≤ frac X :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  have hcut : frac X ≤ x * min 1 y := (div_le_iff₀' hx).mp hy
  have hsub : segment i ⊆ Ioo 0 (x*min 1 y) :=
    Ioo_subset_Ioo (by positivity) (hedge.trans hcut)
  rw [visible, tile_cut hx, width, span, inter_eq_self_of_subset_left hsub, segment_length, wid]

end JointEntropy.Grid.MinAxis
