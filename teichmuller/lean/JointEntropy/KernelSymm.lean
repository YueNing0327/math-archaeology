import JointEntropy.KernelDefs

/-!
# Uniform ranks on each axis

Pair rankings by interchanging the ranks of two members of the set.
Each ranking has exactly one minimum on a nonempty set. The product
identity then sums all axis rankings without an independence assumption.
-/

noncomputable section
open Set
open scoped Classical

namespace JointEntropy.Grid

variable {d m : ℕ} {A : Set (Fin m)} {i j : Fin m}

/-- The single minimum of a ranking contributes unit total weight. -/
theorem first_sum (σ : Equiv.Perm (Fin m)) (hA : A.Nonempty) :
    (∑ i ∈ A.toFinite.toFinset, first σ A i) = 1 := by
  have hs : A.toFinite.toFinset.Nonempty :=
    ⟨hA.choose, A.toFinite.mem_toFinset.mpr hA.choose_spec⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A.toFinite.toFinset σ hs
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact ite_eq_left ⟨A.toFinite.mem_toFinset.mp hi, fun j hj =>
      hmin j (A.toFinite.mem_toFinset.mpr hj)⟩
  · intro j hj hji
    refine ite_eq_right fun h => hji (σ.injective (le_antisymm ?_ (hmin j hj)))
    exact h.2 i (A.toFinite.mem_toFinset.mp hi)

private lemma first_swap (hi : i ∈ A) (hj : j ∈ A) (σ : Equiv.Perm (Fin m)) :
    first σ A i = first (σ * Equiv.swap i j) A j := by
  have hmem (x : Fin m) (hx : x ∈ A) : Equiv.swap i j x ∈ A := by
    rcases eq_or_ne x i with rfl | hxi
    · rwa [Equiv.swap_apply_left]
    rcases eq_or_ne x j with rfl | hxj
    · rwa [Equiv.swap_apply_right]
    rwa [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have heq : (∀ x ∈ A, σ i ≤ σ x) ↔ (∀ x ∈ A, σ i ≤ σ (Equiv.swap i j x)) := by
    constructor
    · exact fun h x hx => h _ (hmem x hx)
    · intro h x hx
      simpa only [Equiv.swap_apply_self] using h _ (hmem x hx)
  simp only [first, hi, hj, true_and, Equiv.Perm.mul_apply, Equiv.swap_apply_right, heq]

private lemma first_equal (hi : i ∈ A) (hj : j ∈ A) :
    (∑ σ : Equiv.Perm (Fin m), first σ A i) = ∑ σ : Equiv.Perm (Fin m), first σ A j :=
  Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (first_swap hi hj)

/-- Unnormalized sum over every permutation, including the empty-set case. -/
theorem first_avg (A : Set (Fin m)) (i : Fin m) :
    (∑ σ : Equiv.Perm (Fin m), first σ A i) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        A.indicator (fun _ => (A.ncard:ℝ)⁻¹) i := by
  by_cases hi : i ∈ A
  · have hA : A.Nonempty := ⟨i, hi⟩
    have hn : (A.ncard:ℝ) ≠ 0 := (Nat.cast_pos.mpr ((Set.ncard_pos A.toFinite).mpr hA)).ne'
    rw [indicator_of_mem hi, ← div_eq_mul_inv, eq_div_iff hn, mul_comm]
    calc
      _ = ∑ _j ∈ A.toFinite.toFinset, ∑ σ : Equiv.Perm (Fin m), first σ A i := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card A]
      _ = ∑ j ∈ A.toFinite.toFinset, ∑ σ : Equiv.Perm (Fin m), first σ A j :=
        Finset.sum_congr rfl fun _ hj => first_equal hi (A.toFinite.mem_toFinset.mp hj)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [first_sum _ hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp [first, hi]

/-- The exact unnormalized joint winning weights, with the empty product
in dimension zero equal to one. -/
theorem win_avg (Q : Fin d → Set (Fin m)) (x : Cell d m) :
    (∑ σ : Rank d m, win Q σ x) =
      (Fintype.card (Rank d m):ℝ) *
        ∏ j, (Q j).indicator (fun _ => ((Q j).ncard:ℝ)⁻¹) (x j) := by
  unfold win Rank
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Equiv.Perm (Fin m))
    (fun j σ => first σ (Q j) (x j))]
  simp_rw [first_avg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow]

end JointEntropy.Grid
end
