/-
SPDX-License-Identifier: Apache-2.0
Raw-power measurements to the previous edition's sharp prediction bound.
-/
import Moments
import Cube

open ProjectionEighth Finset
noncomputable section
namespace MomentBridge

variable {J : Type*} [Fintype J]

def reading (A : Table J) (t : ℝ) : ℝ :=
  ∑ i, (A i false ^ t + A i true ^ t)

theorem card_cells (A : Table J) : (cells A).card = Fintype.card J * 2 := by
  simp [cells, Multiset.card_sum]

theorem nonneg_cells {A : Table J} (h : ∀ x z, 0 ≤ A x z) : nonneg (cells A) := by
  intro v hv
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hv
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> exact h _ _

theorem measured (A : Table J) (t : ℝ) :
    power (cells A) t = reading A t := by
  let μ : Multiset ℝ →+ ℝ := {
    toFun m := power m t
    map_zero' := by simp [power]
    map_add' := by intro m n; simp [power] }
  change μ (cells A) = _
  rw [cells,map_sum]
  simp [μ, power, reading]

theorem at_one (A : Table J) : reading A 1 = total A := by
  simp [reading,total]

theorem measured_rigid {A B : Table J} {T : Finset ℝ}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z)
    (size : (different (cells A) (cells B)).card ≤ T.card)
    (positive : ∀ t ∈ T, 0 < t)
    (equal : ∀ t ∈ T, reading A t = reading B t) :
    cells A = cells B := by
  apply rigid (nonneg_cells ha) (nonneg_cells hb) (by rw [card_cells,card_cells]) size positive
  exact fun t ht => by rw [measured,measured,equal t ht]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem same_total {A B : Table (ι → Bool)} (faces : SameFaces A B) :
    total A = total B :=
  sum_congr rfl (fun i _ => faces.1 i)

/-- The order 1 is free once the labelled key marginal is available. -/
theorem add_one {A B : Table (ι → Bool)} {T : Finset ℝ}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z)
    (faces : SameFaces A B)
    (size : (different (cells A) (cells B)).card ≤ (insert (1:ℝ) T).card)
    (positive : ∀ t ∈ T, 0 < t)
    (equal : ∀ t ∈ T, reading A t = reading B t) :
    cells A = cells B := by
  refine measured_rigid ha hb size ?_ ?_
  · intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact zero_lt_one
    · exact positive _ h
  · intro t ht
    rcases mem_insert.mp ht with rfl | h
    · rw [at_one,at_one,same_total faces]
    · exact equal _ h

/-- Exact positive real moments imply the 1/8 prediction bound. -/
theorem finite_eighth {A B : Table (ι → Bool)} {T : Finset ℝ}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z)
    (faces : SameFaces A B)
    (size : (support (cells A) (cells B)).card ≤ T.card)
    (positive : ∀ t ∈ T, 0 < t) (equal : ∀ t ∈ T, reading A t = reading B t) :
    cells A = cells B ∧ 8 * |hits A - hits B| ≤ total A := by
  have same := support_rigid (nonneg_cells ha) (nonneg_cells hb)
    (by rw [card_cells,card_cells]) size positive
    (fun t ht => by rw [measured,measured,equal t ht])
  exact ⟨same,cube_bound ha hb faces same⟩

theorem sparse_eighth {A B : Table (ι → Bool)} {T : Finset ℝ}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z)
    (faces : SameFaces A B)
    (size : (different (cells A) (cells B)).card ≤ (insert (1:ℝ) T).card)
    (positive : ∀ t ∈ T, 0 < t) (equal : ∀ t ∈ T, reading A t = reading B t) :
    cells A = cells B ∧ 8 * |hits A - hits B| ≤ total A := by
  have same := add_one ha hb faces size positive equal
  exact ⟨same,cube_bound ha hb faces same⟩

end MomentBridge
