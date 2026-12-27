import JointEntropy.MinAxisDefs2
import JointEntropy.MinAxisGood
import JointEntropy.MinAxisTile
import JointEntropy.MinAxisVisible

/-! Finance each visible slice once. Below the best good row, empty
positions use the second wall of a bad column or the reserve of a good
one. Above it, the entire occupied column consists of bad rows. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Quart JointEntropy.Cross

variable {m : ℕ} {x y : ℝ} {I J : Rows m} {j : Fin m} {R : Fin m → ℝ}

private theorem row_nz {X : Set (Fin m)} (hj : j ∈ X) : nz X :=
  div_pos (Nat.cast_pos.mpr ((ncard_pos X.toFinite).mpr ⟨j,hj⟩))
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt))

private theorem len_le (hx : 0 < x) {U V : Set (Fin m)} (h : U ⊆ V) :
    nlen x U ≤ nlen x V :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (ncard_le_ncard h)) (Nat.cast_nonneg _)) hx.le

private theorem low_pos {s : ℝ} (hs : 0 < s) : 0 ≤ low s := by
  unfold low
  split
  · rename_i h
    exact (le_trans (by unfold floorU; positivity) (floor_le_U ⟨hs,h⟩)).trans (min_le_right _ _)
  · exact le_rfl

private theorem in_line (hy : y ∈ tile x j) (X : Set (Fin m)) :
    y ∈ stretch x X ↔ j ∈ X := by
  refine ⟨fun h => ?_, fun hj => mem_stretch.mpr ⟨j, hj, hy⟩⟩
  obtain ⟨i, hi, hz⟩ := mem_stretch.mp h
  have he : i = j := by
    by_contra ne
    exact disjoint_left.mp (tile_disjoint x ne) hz hy
  exact he ▸ hi

private theorem col_sub (h : backing x I J j y R) : J j ⊆ deck I :=
  fun i hi => row_nz ((h.opposite i j).mpr hi)

private theorem top_pos (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : y < goodTop x I) : 0 < nlen x (J j) := by
  have hy₀ : 0 < y := tile_sub hx j hy
  by_contra hn
  refine hu.not_ge (csSup_le (insert_nonempty _ _) ?_)
  rintro z (rfl|⟨i,rfl⟩)
  · exact hy₀.le
  dsimp only
  split
  · exact hy₀.le
  · rename_i hg
    refine good_after hx hg hy fun hj => hn ?_
    exact div_pos (row_nz ((h.opposite i j).mp hj)) hx

private theorem remote_col (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : goodTop x I < y) : nlen x (J j) ≤ budget x I := by
  refine len_le hx (show J j ⊆ poor I from ?_)
  intro i hi
  change bad (I i)
  by_contra hn
  have he : nlen x (I i) ≤ goodTop x I := by
    apply le_csSup ((finite_range _).insert _).bddAbove
    exact Or.inr ⟨i, ite_eq_right hn⟩
  exact hu.not_ge ((good_before hx hn hy ((h.opposite i j).mpr hi)).le.trans he)

private theorem far_bound (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : ¬(y < goodTop x I ∧ y < 1)) :
    creditSum x I y ≤ debit x I J j y R := by
  have hg : 0 ≤ (if bad (J j) then gift y else 0) := by
    unfold gift
    split_ifs <;> linarith
  refine le_trans ?_ (le_add_of_nonneg_left hg)
  refine Finset.sum_le_sum fun i _ => ?_
  have hf : 0 ≤ finance x I j i y (R i) := by
    unfold finance
    split
    · exact mul_nonneg (visible_nonneg _ _ _) (h.nonneg _ (by assumption))
    · exact le_rfl
  unfold credit
  split
  · rename_i hb
    simp only [fuel, ite_eq_right hu, stretch_volume hx]
    split
    · rename_i ht
      have hj := (in_line hy _).mp ht.2.2
      rw [finance, ite_eq_left hj]
      exact mul_le_mul_of_nonneg_left (h.remote i hj (remote_col hx hy h ht.2.1) hb.2)
        (visible_nonneg _ _ _)
    · rw [mul_zero]; exact hf
  · rw [mul_zero]; exact hf

private def share (x y : ℝ) (X : Set (Fin m)) := ∑ i ∈ X.toFinset, visible x i y

private theorem share_nonneg (x y : ℝ) (X : Set (Fin m)) : 0 ≤ share x y X :=
  Finset.sum_nonneg fun _ _ => visible_nonneg _ _ _

private theorem share_union (hx : 0 < x) (hy : 0 < y) {X V D : Set (Fin m)}
    (hs : X ∪ V ⊆ D) (hd : Disjoint X V) :
    share x y X + share x y V ≤ min (nlen x D) 1 := by
  have hd' : Disjoint X.toFinset V.toFinset := Finset.disjoint_left.mpr fun _ he hj =>
    disjoint_left.mp hd (mem_toFinset.mp he) (mem_toFinset.mp hj)
  have hv := visible_sum hx (X ∪ V) hy
  rw [toFinset_union, Finset.sum_union hd'] at hv
  exact hv.trans (min_le_min (len_le hx hs) (min_le_left _ _))

private theorem share_zero (x y : ℝ) (X : Set (Fin m))
    (h : ∀ i ∈ X, visible x i y = 0) : share x y X = 0 :=
  Finset.sum_eq_zero fun i hi => h i (mem_toFinset.mp hi)

private theorem reserve_enough {r L s : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    (hs : s + r ≤ min L 1) : s ≤ r * (1/r - 1/L) := by
  have hL := hr.trans_le hrL
  rw [mul_sub, mul_one_div_cancel hr.ne', ← mul_div_assoc, mul_one]
  rcases le_total L 1 with hh|hh
  · have hr' : r / L ≤ r + (1-L) := by
      rw [div_le_iff₀ hL]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hrL) (sub_nonneg.mpr hh)]
    linarith only [hr', (le_min_iff.mp hs).1]
  · have hr' : r/L ≤ r := div_le_self hr.le hh
    linarith only [hr', (le_min_iff.mp hs).2]

private theorem good_reserve (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : y < goodTop x I ∧ y < 1) (hg : ¬bad (J j)) :
    share x y (poor I \ J j) ≤
      share x y (J j) * (1/nlen x (J j) - 1/nlen x (deck I)) := by
  have hr := top_pos hx hy h hu.1
  have hrL := len_le hx (col_sub h)
  rcases le_total (nlen x (J j)) y with hl|hl
  · have he : share x y (J j) = nlen x (J j) := by
      rw [share, nlen_sum]
      exact Finset.sum_congr rfl fun i hi =>
        visible_full hx (mem_toFinset.mp hi) (good_lower hg) (le_min (hl.trans hu.2.le) hl)
    rw [he]
    apply reserve_enough hr hrL
    rw [← he]
    refine share_union hx (tile_sub hx j hy) ?_ (disjoint_left.mpr fun _ hi => hi.2)
    rintro i (hi|hi)
    · exact bad_nonempty hi.1
    · exact col_sub h hi
  · have he : share x y (poor I \ J j) = 0 := by
      refine share_zero x y _ fun i hi => ?_
      have hz : tile x i ∩ Ioo 0 (min 1 y) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        have hbelow := good_after hx hg hz.1 hi.2
        exact (hz.2.2.trans_le (min_le_right _ _)).not_ge (hl.trans hbelow)
      rw [visible, hz, measureReal_empty]
    rw [he]
    exact mul_nonneg (share_nonneg _ _ _) (sub_nonneg.mpr (one_div_le_one_div_of_le hr hrL))

private theorem hole_pay (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : y < goodTop x I ∧ y < 1) :
    share x y (poor I \ J j) * (γ-gap (budget x I) y) ≤
    (if bad (J j) then gift y else 0) +
      share x y (J j) * (1/nlen x (J j) - 1/nlen x (deck I)) := by
  have hv : share x y (poor I \ J j) ≤ budget x I :=
    (visible_sum hx (poor I \ J j) (tile_sub hx j hy)).trans
      ((min_le_left _ _).trans (len_le hx sdiff_subset))
  have hn := share_nonneg x y (poor I \ J j)
  by_cases hg : bad (J j)
  · rw [ite_eq_left hg, gift, ite_eq_left hu.2]
    have hΔ := sub_nonneg.mpr (one_div_le_one_div_of_le (top_pos hx hy h hu.1)
      (len_le hx (col_sub h)))
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (share_nonneg _ _ _) hΔ))
    have hgift : 0 ≤ 1 - 0.71*y := by linarith only [hu.2]
    rcases (hn.trans hv).eq_or_lt with hb|hb
    · rw [le_antisymm (hv.trans_eq hb.symm) hn, zero_mul]; exact hgift
    have hg' : γ-gap (budget x I) y ≤ (1-0.71*y)/budget x I :=
      sub_le_comm.mpr (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left hg' hn).trans ?_
    refine (mul_le_mul_of_nonneg_right hv (div_nonneg hgift hb.le)).trans_eq ?_
    exact mul_div_cancel₀ _ hb.ne'
  · rw [ite_eq_right hg, zero_add]
    refine le_trans ?_ (good_reserve hx hy h hu hg)
    exact mul_le_of_le_one_right hn ((sub_le_self _ (le_max_left _ _)).trans
      (by norm_num [γ]))

private theorem near_cell (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : y < goodTop x I ∧ y < 1) (i : Fin m) :
    visible x i y * credit x I i y +
      (if i ∈ J j then visible x i y else 0) * (1/nlen x (J j) - 1/nlen x (deck I)) ≤
    (if i ∈ poor I \ J j then visible x i y else 0) * (γ-gap (budget x I) y) +
      finance x I j i y (R i) := by
  have hv := visible_nonneg x i y
  by_cases hi : i ∈ J j
  · have hj := (h.opposite i j).mpr hi
    have he : i ∉ poor I \ J j := fun ht => ht.2 hi
    rw [ite_eq_right he, zero_mul, zero_add, ite_eq_left hi, finance, ite_eq_left hj,
      ← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans (add_le_add_left ?_ _) (h.reached i hj)) hv
    unfold credit
    split
    · simp only [fuel, ite_eq_left hu, stretch_volume hx, ite_eq_left ((in_line hy _).mpr hj), le_refl]
    · exact low_pos (div_pos (row_nz hj) hx)
  · have hj := mt (h.opposite i j).mp hi
    rw [ite_eq_right hi, zero_mul, add_zero, finance, ite_eq_right hj, add_zero]
    by_cases he : bad (I i)
    · rw [ite_eq_left (show i ∈ poor I \ J j from ⟨he,hi⟩)]
      apply mul_le_mul_of_nonneg_left _ hv
      unfold credit
      split
      · simp only [fuel, ite_eq_left hu, ite_eq_right (mt (in_line hy _).mp hj), le_refl]
      · have hb : 0 ≤ budget x I := div_nonneg (frac_mem _).1 hx.le
        exact sub_nonneg.mpr (max_le (by norm_num [γ])
          (sub_le_self _ (div_nonneg (by linarith only [hu.2]) hb)))
    · rw [ite_eq_right (show i ∉ poor I \ J j from fun ht => he ht.1), zero_mul,
        credit, ite_eq_right (fun ht => he ht.1), mul_zero]

private theorem share_eq (x y : ℝ) (X : Set (Fin m)) :
    share x y X = ∑ i, if i ∈ X then visible x i y else 0 := by
  simpa only [share, mem_toFinset] using
    (Fintype.sum_ite_mem X.toFinset (fun i => visible x i y)).symm

private theorem near_bound (hx : 0 < x) (hy : y ∈ tile x j) (h : backing x I J j y R)
    (hu : y < goodTop x I ∧ y < 1) :
    creditSum x I y ≤ debit x I J j y R := by
  have h1 := hole_pay hx hy h hu
  have h2 :
      creditSum x I y + share x y (J j) * (1/nlen x (J j) - 1/nlen x (deck I)) ≤
      share x y (poor I \ J j) * (γ-gap (budget x I) y) +
      ∑ i, finance x I j i y (R i) := by
    rw [creditSum, share_eq, share_eq, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ poor I \ J j <;>
      simpa only [hi, ite_true, ite_false] using near_cell hx hy h hu i
  unfold debit
  linarith only [h1,h2]

theorem credit_bound [NeZero m] (hx : 0 < x) (hy : y ∈ tile x j)
    (h : backing x I J j y R) : creditSum x I y ≤ debit x I J j y R := by
  by_cases hu : y < goodTop x I ∧ y < 1
  · exact near_bound hx hy h hu
  · exact far_bound hx hy h hu

end JointEntropy.Grid.MinAxis
end

