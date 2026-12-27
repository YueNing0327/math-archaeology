import JointEntropy.MinAxisDefs

/-! The rank of an occupied cell is its physical upper boundary plus
the full cells above. An ordered pair of distinct occupied cells counts
once; the same-cell pair contributes half the product of the lengths. -/

open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Ramp

variable {m : ℕ} {X Y : Set (Fin m)} {y : ℝ}

theorem rank_edge (X : Set (Fin m)) (j : Fin m) : edgeTop j ≤ rank X j :=
  le_add_of_nonneg_right (frac_mem _).1

theorem rank_mono (h : X ⊆ Y) (j : Fin m) : rank X j ≤ rank Y j :=
  add_le_add_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (ncard_le_ncard (inter_subset_inter_left _ h))) (Nat.cast_nonneg _)) _

theorem rank_ge (X : Set (Fin m)) (j : Fin m) : frac X ≤ rank X j := by
  have hs : X ⊆ Iic j ∪ (X ∩ Ioi j) := by
    intro i hi
    exact (le_or_gt i j).imp id fun h => ⟨hi,h⟩
  have hc := (ncard_le_ncard hs).trans (ncard_union_le _ _)
  rw [← Finset.coe_Iic, ncard_coe_finset, Fin.card_Iic] at hc
  rw [rank, edgeTop, frac, frac, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

private theorem top_le_bottom {i j : Fin m} (h : i < j) : edgeTop i ≤ (j.val:ℝ)/m :=
  div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) (Nat.cast_nonneg _)

private theorem upper_cell {j : Fin m} (X : Set (Fin m)) :
    strip (X ∩ Ioi j) ⊆ Ioi (edgeTop j) := by
  intro z hz
  obtain ⟨k, hk, hz'⟩ := mem_strip.mp hz
  exact (top_le_bottom hk.2).trans_lt hz'.1

theorem rank_eq {j : Fin m} (hj : j ∈ X) (hy : y ∈ segment j) :
    rank X j = y + volume.real (strip X ∩ Ioi y) := by
  have ht : y < edgeTop j := hy.2
  have he : strip X ∩ Ioi y = Ioo y (edgeTop j) ∪ strip (X ∩ Ioi j) := by
    ext z
    constructor
    · rintro ⟨hz,hyz⟩
      obtain ⟨k,hk,hz'⟩ := mem_strip.mp hz
      rcases lt_trichotomy k j with hkj|rfl|hjk
      · exact (((hz'.2.trans_le (top_le_bottom hkj)).trans hy.1).not_ge hyz.le).elim
      · exact Or.inl ⟨hyz,hz'.2⟩
      · exact Or.inr (mem_strip.mpr ⟨k,⟨hk,hjk⟩,hz'⟩)
    · rintro (hz|hz)
      · exact ⟨mem_strip.mpr ⟨j,hj,hy.1.trans hz.1,hz.2⟩,hz.1⟩
      · obtain ⟨k,hk,hz'⟩ := mem_strip.mp hz
        exact ⟨mem_strip.mpr ⟨k,hk.1,hz'⟩,ht.trans ((top_le_bottom hk.2).trans_lt hz'.1)⟩
  have hd : Disjoint (Ioo y (edgeTop j)) (strip (X ∩ Ioi j)) :=
    disjoint_left.mpr fun _ hz hz' => hz.2.not_ge (upper_cell X hz').le
  rw [he, measureReal_union hd (strip_measurable _) measure_Ioo_lt_top.ne
    (measure_ne_top_of_subset (strip_sub _) measure_Ioo_lt_top.ne),
    Real.volume_real_Ioo_of_le ht.le, strip_volume, rank]
  ring

private theorem pairs (T : Finset (Fin m)) :
    (∑ j ∈ T, ((((T : Set (Fin m)) ∩ Ioi j).ncard:ℝ) + 1/2)) = (T.card:ℝ)^2/2 := by
  induction T using Finset.induction_on_min_value (fun j : Fin m => j) with
  | empty => simp
  | insert i T hi hmin ih =>
    have hs : (T : Set (Fin m)) ⊆ Ioi i := by
      intro j hj
      exact lt_of_le_of_ne (hmin j hj) fun he => hi (he.symm ▸ hj)
    have h₁ : (insert i (T : Set (Fin m))) ∩ Ioi i = T := by
      rw [insert_inter_of_notMem (show i ∉ Ioi i from lt_irrefl i),
        inter_eq_self_of_subset_left hs]
    have h₂ :
        (∑ j ∈ T, ((((insert i (T : Set (Fin m))) ∩ Ioi j).ncard:ℝ) + 1/2)) =
        (∑ j ∈ T, ((((T : Set (Fin m)) ∩ Ioi j).ncard:ℝ) + 1/2)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [insert_inter_of_notMem (show i ∉ Ioi j from not_lt.mpr (hmin j hj))]
    rw [Finset.coe_insert, Finset.sum_insert hi, h₁, ncard_coe_finset, h₂, ih,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

private theorem segment_moment (j : Fin m) :
    (∫ z in segment j, z) = (edgeTop j - (1/2)/(m:ℝ))/m := by
  have hj : (j.val:ℝ)/m ≤ ((j.val:ℝ)+1)/m :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  rw [segment, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hj,
    integral_id, edgeTop]
  ring

theorem rank_formula [NeZero m] (X : Set (Fin m)) :
    Site.B X 1 = (∑ j ∈ X.toFinset, rank X j)/(m:ℝ) := by
  have he : strip X = ⋃ j ∈ X.toFinset, segment j := by simp [strip]
  have hd : (↑X.toFinset : Set (Fin m)).PairwiseDisjoint segment :=
    fun _ _ _ _ h => segment_disjoint h
  have hi (j : Fin m) : IntegrableOn (fun t => t) (segment j) :=
    continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm : (∫ y in strip X, y) = ∑ j ∈ X.toFinset, (edgeTop j - (1/2)/(m:ℝ))/m := by
    rw [he, integral_biUnion_finset _ (fun j _ => segment_measurable j) hd (fun j _ => hi j)]
    exact Finset.sum_congr rfl fun j _ => segment_moment j
  have hp := pairs X.toFinset
  rw [Set.coe_toFinset, ← ncard_eq_toFinset_card'] at hp
  have ht : (frac X)^2/2 = ∑ j ∈ X.toFinset, ((((X ∩ Ioi j).ncard:ℝ) + 1/2)/m)/m := by
    rw [← Finset.sum_div, ← Finset.sum_div, hp, frac]
    ring
  rw [Site.B, len_one, cut, inter_eq_self_of_subset_left (strip_sub X), hm, ht,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rank, frac]
  ring

end JointEntropy.Grid.MinAxis
