import JointEntropy.KernelDefs

/-! Front segments and tensorization of box averages on finite grids.
The denominator convention includes empty slices; only the one-dimensional
union comparison requires a nonempty slice. -/

open Set
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ}

theorem front_lower (A : Set (Fin m)) : IsLowerSet (front A) :=
  fun _ _ h hA => lt_of_le_of_lt (Fin.val_le_of_le h) hA

theorem front_card (A : Set (Fin m)) : (front A).ncard = A.ncard := by
  have h : A.ncard ≤ m := by simpa using ncard_le_card A
  have he : front A = Fin.castLE h '' (univ : Set (Fin A.ncard)) := by
    ext i
    constructor
    · exact fun hi => ⟨⟨i.val, hi⟩, mem_univ _, rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact j.isLt
  rw [he, ncard_image_of_injective _ (Fin.castLE_injective h), ncard_univ]
  simp

private theorem indicator_one_front_sum (S : Set (Fin m)) :
    (∑ i, S.indicator (fun _ => (1:ℝ)) i) = S.ncard := by
  simpa [ncard_eq_toFinset_card'] using
    Finset.sum_indicator_subset (fun _ => (1 : ℝ)) (Finset.subset_univ S.toFinset)

/-- The two lower sets are nested; hence their intersection has the smaller
of the two cardinalities.  Compare it with the two obvious lower bounds on
the size of the union of the original slice and Q. -/
theorem firstMean_indicator {A Q : Set (Fin m)} (hQ : IsLowerSet Q) (hA : A.Nonempty) :
    (Q.ncard:ℝ) * (((A ∪ Q).ncard:ℝ)⁻¹) ≤ firstMean A (Q.indicator (fun _ => 1)) := by
  have ha : 0 < (A.ncard:ℝ) := by exact_mod_cast (ncard_pos (toFinite _)).mpr hA
  have h₁ : (A.ncard:ℝ) ≤ (A ∪ Q).ncard := by
    exact_mod_cast ncard_mono (subset_union_left (s := A) (t := Q))
  have h₂ : (Q.ncard:ℝ) ≤ (A ∪ Q).ncard := by
    exact_mod_cast ncard_mono (subset_union_right (s := A) (t := Q))
  rw [firstMean, indicator_indicator, indicator_one_front_sum, ← div_eq_mul_inv, inv_mul_eq_div]
  rcases (front_lower A).total hQ with h | h
  · rw [inter_eq_left.mpr h, front_card, div_self ha.ne']
    exact (div_le_iff₀ (ha.trans_le h₁)).mpr (by simpa using h₂)
  · rw [inter_eq_right.mpr h]
    exact div_le_div_of_nonneg_left (by positivity) ha h₁

/-- Factoring the indicator of the product box does not require that
every factor be nonempty. -/
private theorem lineBox_tensor (E : Set (Cell d m)) (w : Fin d → Fin m → ℝ)
    (x y : Cell d m) :
    (lineBox E x).indicator (monoTensor w) y =
      ∏ j, (front (line E j x)).indicator (w j) (y j) := by
  by_cases hy : y ∈ lineBox E x
  · rw [indicator_of_mem hy, monoTensor]
    exact Finset.prod_congr rfl fun j _ =>
      (indicator_of_mem (mem_pi.mp hy j (mem_univ j)) (w j)).symm
  · rw [indicator_of_notMem hy]
    have h : ∃ j, y j ∉ front (line E j x) := by
      by_contra! hall
      exact hy (mem_pi.mpr fun j _ => hall j)
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj (w j))).symm

/-- A pure tensor separates into independent first-segment means. -/
theorem boxMean_tensor (E : Set (Cell d m)) (w : Fin d → Fin m → ℝ) (x : Cell d m) :
    boxMean E (monoTensor w) x = ∏ j, firstMean (line E j x) (w j) := by
  unfold boxMean weightSum firstMean
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Fintype.prod_sum
    (κ := fun _ : Fin d => Fin m) (fun j i => (front (line E j x)).indicator (w j) i)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => lineBox_tensor E w x y)

end JointEntropy.Grid
