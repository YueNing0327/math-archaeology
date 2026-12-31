/-
SPDX-License-Identifier: Apache-2.0
A one-column signed variation bound for a monotone submodular function.
Neither distributivity of the lattice nor disjointness is required.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SignedBudget
noncomputable section
open Finset

variable {L : Type*} [Lattice L]

def Submodular (H : L → ℝ) : Prop :=
  ∀ s t, H (s ⊔ t) + H (s ⊓ t) ≤ H s + H t

def gain (H : L → ℝ) (s t : L) : ℝ := H (s ⊔ t) - H s

/-- Successive row increment at the new column, minus that at the old column. -/
def mixed (H : L → ℝ) (A : ℕ → L) (Y Y' Z Z' : L) (i : ℕ) : ℝ :=
  H (A (i+1) ⊔ Y' ⊔ Z') - H (A i ⊔ Y' ⊔ Z') -
  H (A (i+1) ⊔ Y ⊔ Z) + H (A i ⊔ Y ⊔ Z)

theorem decreasing (H : L → ℝ) (hm : Monotone H) (hs : Submodular H)
    {s t : L} (hst : s ≤ t) (u : L) :
    gain H t u ≤ gain H s u := by
  have a := hs (s ⊔ u) t
  rw [sup_right_comm, sup_eq_right.mpr hst] at a
  have b := hm (le_inf (le_sup_left : s ≤ s ⊔ u) hst)
  unfold gain
  linarith only [a,b]

/-- Decompose the mixed difference using the same base in both columns. -/
theorem split (H : L → ℝ) (A : ℕ → L) {Y Y' Z Z' : L}
    (hy : Y ≤ Y') (hz : Z' ≤ Z) (i : ℕ) :
    let G := fun k t => gain H (A k ⊔ Y ⊔ Z') t
    mixed H A Y Y' Z Z' i =
      (G i Z - G (i+1) Z) - (G i Y' - G (i+1) Y') := by
  have ry (k : ℕ) : A k ⊔ Y ⊔ Z' ⊔ Y' = A k ⊔ Y' ⊔ Z' := by
    rw [sup_right_comm, sup_assoc (A k) Y Y', sup_eq_right.mpr hy]
  have rz (k : ℕ) : A k ⊔ Y ⊔ Z' ⊔ Z = A k ⊔ Y ⊔ Z := by
    rw [sup_assoc, sup_eq_right.mpr hz]
  dsimp only [mixed,gain]
  simp only [ry,rz]
  linarith

/-- Take positive parts before adding. The remainder is retained. -/
theorem telescope (H : L → ℝ) (hm : Monotone H) (hs : Submodular H)
    (m : ℕ) (A : ℕ → L) (ha : ∀ i < m, A i ≤ A (i+1))
    {Y Y' Z Z' : L} (hy : Y ≤ Y') (hz : Z' ≤ Z) :
    let G := fun k t => gain H (A k ⊔ Y ⊔ Z') t
    (∑ i ∈ range m, max (mixed H A Y Y' Z Z' i) 0) ≤ G 0 Z - G m Z ∧
    (∑ i ∈ range m, max (-mixed H A Y Y' Z Z' i) 0) ≤ G 0 Y' - G m Y' := by
  intro G
  have drop (i : ℕ) (hi : i ∈ range m) (t : L) : 0 ≤ G i t - G (i+1) t := by
    apply sub_nonneg.mpr
    exact decreasing H hm hs
      (sup_le_sup (sup_le_sup (ha i (mem_range.mp hi)) le_rfl) le_rfl) t
  have endSum (t : L) : (∑ i ∈ range m, (G i t - G (i+1) t)) = G 0 t - G m t :=
    sum_range_sub' (fun i => G i t) m
  constructor
  · rw [← endSum]
    refine sum_le_sum (fun i hi => max_le ?_ (drop i hi Z))
    change mixed _ _ _ _ _ _ _ ≤ G i Z - G (i+1) Z
    exact (split H A hy hz i).le.trans (sub_le_self _ (drop i hi Y'))
  · rw [← endSum]
    refine sum_le_sum (fun i hi => max_le ?_ (drop i hi Y'))
    have eq : mixed H A Y Y' Z Z' i =
        (G i Z - G (i+1) Z) - (G i Y' - G (i+1) Y') := split H A hy hz i
    rw [eq,neg_sub]
    exact sub_le_self _ (drop i hi Z)

/-- The two budgets are separate: the positive part spends the removed
    signal, the negative part spends the incoming signal. -/
theorem column_budget (H : L → ℝ) (hm : Monotone H) (hs : Submodular H)
    (m : ℕ) (A : ℕ → L) (ha : ∀ i < m, A i ≤ A (i+1))
    {Y Y' Z Z' : L} (hy : Y ≤ Y') (hz : Z' ≤ Z) :
    (∑ i ∈ range m, max (mixed H A Y Y' Z Z' i) 0) ≤ H Z - H Z' ∧
    (∑ i ∈ range m, max (-mixed H A Y Y' Z Z' i) 0) ≤ H Y' - H Y := by
  let G := fun k t => gain H (A k ⊔ Y ⊔ Z') t
  have bound (b t : L) (hb : b ≤ A 0 ⊔ Y ⊔ Z') (ht : b ≤ t) :
      G 0 t - G m t ≤ H t - H b := by
    have pos : 0 ≤ G m t := sub_nonneg.mpr (hm le_sup_left)
    have g := decreasing H hm hs hb t
    have eq : gain H b t = H t - H b := by rw [gain,sup_eq_right.mpr ht]
    exact (sub_le_self _ pos).trans (g.trans_eq eq)
  have pair := telescope H hm hs m A ha hy hz
  exact ⟨pair.1.trans (bound Z' Z le_sup_right hz),
    pair.2.trans (bound Y Y' (le_sup_right.trans le_sup_left) hy)⟩

end
end SignedBudget
