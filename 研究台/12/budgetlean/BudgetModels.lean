/-
SPDX-License-Identifier: Apache-2.0
Instances of the same signed column bound. Imported desk sources are unchanged.
-/
import MonotoneBudget
import Conjectures.InfoInequalities.Submodular
import Conjectures.CenterManuscripts.ComponentClassification

namespace SignedBudget
noncomputable section
open Finset

section DiscreteEntropy
open EntropyFiber
variable {n k : ℕ}

/-- Exact entropy expression in the desk theorem, using its own cell masses. -/
def entropy (p : Ω n k → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x, -(p x * Real.log (mass p S x))

/-- Reading more coordinates refines the cell. -/
theorem mass_antitone (p : Ω n k → ℝ) (hp : ∀ x, 0 ≤ p x)
    {S T : Finset (Fin n)} (hst : S ⊆ T) (x : Ω n k) :
    mass p T x ≤ mass p S x := by
  have inc : cell T x ⊆ cell S x := by
    intro y hy
    exact (EntropyFiber.mem S x y).mpr fun i hi =>
      (EntropyFiber.mem T x y).mp hy i (hst hi)
  exact sum_le_sum_of_subset_of_nonneg inc fun z _ _ => hp z

/-- Zero atoms vanish. On positive atoms the containing cell is positive too. -/
theorem entropy_monotone (p : Ω n k → ℝ) (hp : ∀ x, 0 ≤ p x) :
    Monotone (entropy p) := by
  intro S T hst
  refine sum_le_sum fun x _ => ?_
  rcases (hp x).eq_or_lt with hzero|hpos
  · simp [← hzero]
  · have hlog := Real.log_le_log (EntropyFiber.positive p hp T x hpos)
      (mass_antitone p hp hst x)
    exact neg_le_neg (mul_le_mul_of_nonneg_left hlog hpos.le)

/-- One arbitrary column step. This is the necessity direction of the signed
    budget projection, not an existence assertion about finite distributions. -/
theorem entropy_budget (p : Ω n k → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (m : ℕ) (A : ℕ → Finset (Fin n)) (ha : ∀ i < m, A i ⊆ A (i+1))
    {Y Y' Z Z' : Finset (Fin n)} (hy : Y ⊆ Y') (hz : Z' ⊆ Z) :
    (∑ i ∈ range m, max (mixed (entropy p) A Y Y' Z Z' i) 0) ≤ entropy p Z - entropy p Z' ∧
    (∑ i ∈ range m, max (-mixed (entropy p) A Y Y' Z Z' i) 0) ≤ entropy p Y' - entropy p Y := by
  have sub : Submodular (entropy p) := fun S T =>
    Conjectures.InfoInequalities.Submodular n k p S T ⟨hp,h1⟩
  exact column_budget _ (entropy_monotone p hp) sub m A ha hy hz

/-- Direct comparison with two supplied budgets. -/
theorem entropy_necessary (p : Ω n k → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (m : ℕ) (A : ℕ → Finset (Fin n)) (ha : ∀ i < m, A i ⊆ A (i+1))
    {Y Y' Z Z' : Finset (Fin n)} (hy : Y ⊆ Y') (hz : Z' ⊆ Z)
    {u v : ℝ} (hu : entropy p Z - entropy p Z' ≤ u) (hv : entropy p Y' - entropy p Y ≤ v) :
    (∑ i ∈ range m, max (mixed (entropy p) A Y Y' Z Z' i) 0) ≤ u ∧
    (∑ i ∈ range m, max (-mixed (entropy p) A Y Y' Z Z' i) 0) ≤ v := by
  obtain ⟨pos,neg⟩ := entropy_budget p hp h1 m A ha hy hz
  exact ⟨pos.trans hu,neg.trans hv⟩

end DiscreteEntropy

section ComponentLists

/-- Values count distinct listed points, not list occurrences. -/
def unionCount (V : ℕ → Set (ℚ × ℚ)) (I : Finset ℕ) : ℝ :=
  ((⋃ i ∈ I, V i).ncard : ℝ)

theorem list_formula (V : ℕ → Set (ℚ × ℚ)) (F : ℕ → Finset (ℚ × ℚ))
    (he : ∀ i, V i = ↑(F i)) (I : Finset ℕ) :
    unionCount V I = ((I.biUnion F).card : ℝ) := by
  classical
  have union_eq : (⋃ i ∈ I, V i) = ↑(I.biUnion F) := by
    have h := Conjectures.CenterManuscripts.ComponentClassification I V F (fun _ => false)
      (fun i _ => by simp [he i])
    simpa using h
  rw [unionCount,union_eq,Set.ncard_coe_finset]

/-- A second application of the very same column theorem, via the finite branch
    of ComponentClassification. Overlaps among the lists need not be disjoint. -/
theorem list_budget (V : ℕ → Set (ℚ × ℚ)) (F : ℕ → Finset (ℚ × ℚ))
    (he : ∀ i, V i = ↑(F i))
    (m : ℕ) (A : ℕ → Finset ℕ) (ha : ∀ i < m, A i ⊆ A (i+1))
    {Y Y' Z Z' : Finset ℕ} (hy : Y ⊆ Y') (hz : Z' ⊆ Z) :
    (∑ i ∈ range m, max (mixed (unionCount V) A Y Y' Z Z' i) 0) ≤ unionCount V Z - unionCount V Z' ∧
    (∑ i ∈ range m, max (-mixed (unionCount V) A Y Y' Z Z' i) 0) ≤ unionCount V Y' - unionCount V Y := by
  have eq := list_formula V F he
  have mo : Monotone (unionCount V) := by
    intro s t hst
    rw [eq,eq]
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left F hst)
  have sub : Submodular (unionCount V) := by
    intro s t
    have inc : (s ∩ t).biUnion F ⊆ s.biUnion F ∩ t.biUnion F :=
      subset_inter
        (biUnion_subset_biUnion_of_subset_left F inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left F inter_subset_right)
    have le := (Nat.add_le_add_left (card_le_card inc) (s.biUnion F ∪ t.biUnion F).card).trans_eq
      (card_union_add_card_inter _ _)
    change unionCount V (s ∪ t) + unionCount V (s ∩ t) ≤ _
    simp only [eq,union_biUnion]
    exact_mod_cast le
  exact column_budget _ mo sub m A ha hy hz

end ComponentLists
end
end SignedBudget
