import JointEntropy.GridDefs
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Lattice

/-! Adjacent shrink/grow comparisons suffice for all finite grid sets.
Of all maximizers choose one with the fewest cells. Every admissible
shrink still maximizes the score, and therefore removes no cell. -/
namespace JointEntropy.Grid
open Set Function

variable {d m : ℕ} {A : Set (Cell d m)} {f : Set (Cell d m) → ℝ}

/-- Move any one coordinate upward, iterating the unit update. -/
private theorem raise_coordinate
    (h : ∀ (x : Cell d m), x ∈ A → ∀ (k : Fin d) (b : Fin m),
      (x k).val + 1 = b.val → update x k b ∈ A)
    (x : Cell d m) (hx : x ∈ A) (k : Fin d) (b : Fin m) (hb : x k ≤ b) :
    update x k b ∈ A := by
  have step (i : ℕ) (hi : (x k).val ≤ i) (him : i < m) :
      update x k ⟨i, him⟩ ∈ A := by
    induction i, hi using Nat.le_induction with
    | base => simpa only [Fin.eta, update_eq_self] using hx
    | succ i _ ih =>
      have hy := h _ (ih (by omega)) k ⟨i+1, him⟩ (by rw [update_self])
      rwa [update_idem] at hy
  exact step b.val hb b.isLt

/-- Raising one coordinate at a time reaches any larger grid cell.
This also covers the zero-dimensional grid and empty axes. -/
theorem upper_update
    (h : ∀ (x : Cell d m), x ∈ A → ∀ (k : Fin d) (b : Fin m),
      (x k).val + 1 = b.val → update x k b ∈ A) :
    IsUpperSet A := by
  intro x y hxy hx
  have hpiece (s : Finset (Fin d)) : s.piecewise y x ∈ A := by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert k s hk ih =>
      rw [Finset.piecewise_insert]
      exact raise_coordinate h _ ih k (y k) (by rw [Finset.piecewise_eq_of_notMem _ _ _ hk]; exact hxy k)
  simpa using hpiece Finset.univ

/-- An upper set attains the unconstrained maximum score. -/
theorem upper_maximizer
    (h : ∀ (A : Set (Cell d m)) (k : Fin d) (a b : Fin m),
      a.val + 1 = b.val → 2*f A ≤ f (shrink k a b A) + f (grow k a b A)) :
    ∃ B : Set (Cell d m), IsUpperSet B ∧ ∀ A, f A ≤ f B := by
  classical
  obtain ⟨C, hC⟩ := Finite.exists_max f
  obtain ⟨B, hB, hmin⟩ := Set.exists_min_image {T | f T = f C} Set.ncard
    (Set.toFinite _) ⟨C, rfl⟩
  change f B = f C at hB
  have hmax (A : Set (Cell d m)) : f A ≤ f B := (hC A).trans_eq hB.symm
  refine ⟨B, upper_update ?_, hmax⟩
  intro x hx k b hab
  have heq : f (shrink k (x k) b B) = f C := by
    apply le_antisymm (hC _)
    linarith only [hB, h B k _ _ hab, hC (grow k (x k) b B)]
  have hsub : shrink k (x k) b B ⊆ B := fun _ hy => hy.1
  have hid := Set.eq_of_subset_of_ncard_le hsub (hmin _ heq)
  have hmem : x ∈ shrink k (x k) b B := hid.symm ▸ hx
  exact hmem.2 rfl

theorem upper_reduction
    (h : ∀ (A : Set (Cell d m)) (k : Fin d) (a b : Fin m),
      a.val + 1 = b.val → 2*f A ≤ f (shrink k a b A) + f (grow k a b A))
    (hu : ∀ A, IsUpperSet A → f A ≤ 0) (A : Set (Cell d m)) : f A ≤ 0 := by
  obtain ⟨B, hB, hmax⟩ := upper_maximizer h
  exact (hmax A).trans (hu B hB)

end JointEntropy.Grid
