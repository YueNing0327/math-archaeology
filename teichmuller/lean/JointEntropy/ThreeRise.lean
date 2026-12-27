import JointEntropy.ThreeDefs

/-!
For a convex weight, moving selected cells left to fill an initial
segment can only decrease their total rise. This needs no connectedness
or monotonicity of the weight.
-/

open Set
namespace JointEntropy.Grid.Three

variable {m : ℕ}

/-- Insert the rightmost cell last. Its index is at least the number of
earlier cells, so its increment dominates that of the next initial cell. -/
private theorem rise_finset (S : Finset (Fin m)) {w : ℝ → ℝ}
    (hw : ConvexOn ℝ (Ici 0) w) :
    w ((S.card:ℝ)/m) - w 0 ≤ ∑ j ∈ S, (w (edgeTop j) - w (edgeBot j)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hlt ih =>
    have hj : j ∉ S := fun h => (hlt j h).false
    have hsub : S ⊆ Finset.Iio j := fun k hk => Finset.mem_Iio.mpr (hlt k hk)
    have hcard : S.card ≤ j.val := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have hleft : (S.card:ℝ)/m ≤ edgeBot j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) hm
    have hstep : (S.card:ℝ)/m ≤ ((S.card:ℝ)+1)/m :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm
    have h := convex_pair hw (by positivity : 0 ≤ (S.card:ℝ)/m) hleft hstep
      (y := edgeTop j) (by unfold edgeBot edgeTop; ring)
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, Finset.sum_insert hj]
    linarith only [h, ih]

theorem rise_convex_all (X : Set (Fin m)) {w : ℝ → ℝ}
    (hw : ConvexOn ℝ (Ici 0) w) : w (frac X) - w 0 ≤ rise X w := by
  have hsum := Finset.sum_indicator_subset (fun j : Fin m => w (edgeTop j) - w (edgeBot j))
    (Finset.subset_univ X.toFinite.toFinset)
  rw [frac, Set.ncard_eq_toFinset_card, rise]
  refine (rise_finset X.toFinite.toFinset hw).trans_eq ?_
  simpa only [Set.Finite.coe_toFinset] using hsum.symm

/-- The span version used by the three-dimensional rectangle comparison. -/
theorem rise_convex [NeZero m] {X : Set (Fin m)} (_hx : spanOK X) {w : ℝ → ℝ}
    (hw : ConvexOn ℝ univ w) : w (frac X) - w 0 ≤ rise X w :=
  rise_convex_all X (hw.subset (subset_univ _) (convex_Ici _))

end JointEntropy.Grid.Three
