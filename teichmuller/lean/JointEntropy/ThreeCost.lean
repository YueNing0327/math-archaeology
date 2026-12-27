import JointEntropy.ThreeDefs

/-! Additivity across a missing coordinate line. No directed grid edge can
touch both open sides, so the physical jump magnitude is additive even
before multiplication by the wall weight. -/
open Set Function
open scoped Classical
namespace JointEntropy.Grid.Three

variable {m : ℕ}

private theorem split_indicator (A : Board m) (i : Fin 2) (j : Fin m)
    (hj : j ∉ project A i) (g : Cell 2 m → ℝ) (x : Cell 2 m) :
    A.indicator g x = {x | x ∈ A ∧ x i < j}.indicator g x +
      {x | x ∈ A ∧ j < x i}.indicator g x := by
  by_cases hx : x ∈ A
  · have hne : x i ≠ j := fun he => hj ⟨x, hx, he⟩
    rcases lt_or_gt_of_ne hne with hl | hr
    · simp [Set.indicator, hx, hl, hl.not_gt]
    · simp [Set.indicator, hx, hr, hr.not_gt]
  · simp [Set.indicator, hx]

theorem split_weight [NeZero m] (A : Board m) (i : Fin 2) (j : Fin m)
    (hj : j ∉ project A i) (g : Cell 2 m → ℝ) :
    weightSum g A = weightSum g {x | x ∈ A ∧ x i < j} +
      weightSum g {x | x ∈ A ∧ j < x i} := by
  unfold weightSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => split_indicator A i j hj g x

private theorem edge_step (x : Cell 2 m) (l i : Fin 2) (h : (x l).val+1 < m) :
    let y := update x l (⟨(x l).val+1,h⟩ : Fin m)
    x i ≤ y i ∧ (y i).val ≤ (x i).val+1 := by
  by_cases hi : i = l
  · subst i
    simp [Fin.le_iff_val_le_val]
  · simp [update_of_ne hi]

private theorem split_jump (A : Board m) (i : Fin 2) (j : Fin m)
    (hj : j ∉ project A i) (l : Fin 2) (g : Cell 2 m → ℝ) (x : Cell 2 m) :
    let L := {x | x ∈ A ∧ x i < j}
    let R := {x | x ∈ A ∧ j < x i}
    |A.indicator g x - after x l (A.indicator g)| =
      |L.indicator g x - after x l (L.indicator g)| +
      |R.indicator g x - after x l (R.indicator g)| := by
  intro L R
  have hs : A.indicator g x = L.indicator g x + R.indicator g x :=
    split_indicator A i j hj g x
  have hn : after x l (A.indicator g) =
      after x l (L.indicator g) + after x l (R.indicator g) := by
    unfold after
    split
    · exact split_indicator A i j hj g _
    · simp
  rw [hs, hn]
  rcases lt_or_ge (x i) j with hx | hx
  · have hz : R.indicator g x = 0 := by
      apply indicator_of_notMem
      exact fun h => hx.not_gt h.2
    have hw : after x l (R.indicator g) = 0 := by
      unfold after
      split
      · rename_i h
        have hle := (edge_step x l i h).2.trans (show (x i).val+1 ≤ j.val from hx)
        apply indicator_of_notMem
        exact fun hy => (not_lt_of_ge (Fin.le_iff_val_le_val.mpr hle)) hy.2
      · rfl
    simp [hz, hw]
  · have hz : L.indicator g x = 0 := by
      apply indicator_of_notMem
      exact fun h => hx.not_gt h.2
    have hw : after x l (L.indicator g) = 0 := by
      unfold after
      split
      · rename_i h
        apply indicator_of_notMem
        exact fun hy => (hx.trans (edge_step x l i h).1).not_gt hy.2
      · rfl
    simp [hz, hw]

theorem split_cost [NeZero m] (A : Board m) (i : Fin 2) (j : Fin m)
    (hj : j ∉ project A i) (w : Pt 2 → ℝ) (l : Fin 2) :
    gridCost w l A = gridCost w l {x | x ∈ A ∧ x i < j} +
      gridCost w l {x | x ∈ A ∧ j < x i} := by
  unfold gridCost gridVar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  exact congrArg (topWall w l x * ·) (split_jump A i j hj l (fun _ => 1) x)

end JointEntropy.Grid.Three
