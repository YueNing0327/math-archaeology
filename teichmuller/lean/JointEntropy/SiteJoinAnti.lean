import JointEntropy.SiteLocalDefs

/-! For a decreasing price each omitted grid increment can only improve
the sum. The full grid ends at min 1 t, not necessarily at t. -/
namespace JointEntropy.Grid.Site

theorem join_antitone {m : ℕ} [NeZero m] (A : Set (Fin m)) {w : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hw : AntitoneOn w (Set.Icc 0 t)) : w t ≤ join A w t := by
  classical
  let f (n : ℕ) := w (min ((n:ℝ)/m) t)
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmem (x : ℝ) (hx : 0 ≤ x) : min x t ∈ Set.Icc 0 t :=
    ⟨le_min hx ht.le, min_le_right _ _⟩
  have hi (i : Fin m) : w (min (edgeTop i) t) - w (min ((i.val:ℝ)/m) t) ≤ 0 := by
    unfold edgeTop
    exact sub_nonpos.mpr (hw (hmem _ (by positivity)) (hmem _ (by positivity))
      (min_le_min_right t (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity))))
  have hall : (∑ i : Fin m, (w (min (edgeTop i) t) - w (min ((i.val:ℝ)/m) t))) =
      w (min 1 t) - w 0 := by
    have hs := Finset.sum_range_sub f m
    rw [← Fin.sum_univ_eq_sum_range] at hs
    simpa only [f, edgeTop, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      min_eq_left ht.le, div_self hm] using hs
  have hsub := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ A.toFinset)
    (fun i _ _ => hi i)
  rw [hall] at hsub
  exact (hw (hmem 1 zero_le_one) (Set.right_mem_Icc.mpr ht.le) (min_le_right _ _)).trans
    (sub_le_iff_le_add'.mp hsub)

end JointEntropy.Grid.Site

