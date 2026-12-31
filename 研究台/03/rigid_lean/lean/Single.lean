/-
SPDX-License-Identifier: Apache-2.0
A single exact order, simultaneously for every integer table of every dimension.
-/
import Generic
import Readings

open ProjectionEighth Finset
noncomputable section
namespace MomentBridge
variable {J : Type*} [Fintype J]

def natCells (A : J → Bool → ℕ) : Multiset ℕ :=
    ∑ i, (({A i false} : Multiset ℕ) + {A i true})

omit [Fintype J] in
def cast (A : J → Bool → ℕ) : Table J := fun x z => (A x z : ℝ)

theorem cast_cells (A : J → Bool → ℕ) :
    (natCells A).map natural = cells (cast A) := by
  let m : Multiset ℕ →+ Multiset ℝ :=
    { toFun s := s.map natural
      map_zero' := by simp
      map_add' := Multiset.map_add natural }
  change m (natCells A) = _
  rw [natCells,map_sum]
  simp [m,cast,natural,cells]

theorem integer_histogram {t : ℝ} (ht : 0 < t) (good : t ∉ bad natural)
    {A B : J → Bool → ℕ} (readings : reading (cast A) t = reading (cast B) t) :
    cells (cast A) = cells (cast B) := by
  rw [← cast_cells, ← cast_cells]
  apply congrArg (Multiset.map natural)
  apply single_integer_order ht good
  · simp [natCells,Multiset.card_sum]
  · rw [cast_cells,cast_cells,measured,measured,readings]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integer_eighth {t : ℝ} (ht : 0 < t) (good : t ∉ bad natural)
    {A B : (ι → Bool) → Bool → ℕ} (faces : SameFaces (cast A) (cast B))
    (readings : reading (cast A) t = reading (cast B) t) :
    cells (cast A) = cells (cast B) ∧
      8 * |hits (cast A) - hits (cast B)| ≤ total (cast A) := by
  have same := integer_histogram ht good readings
  exact ⟨same,cube_bound (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) faces same⟩

theorem uniform_order :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t : ℝ, 0 < t → t ∉ E →
      ∀ (n : ℕ) (A B : (Fin n → Bool) → Bool → ℕ), SameFaces (cast A) (cast B) →
      reading (cast A) t = reading (cast B) t →
      cells (cast A) = cells (cast B) ∧
        8 * |hits (cast A) - hits (cast B)| ≤ total (cast A) :=
  ⟨bad natural,countable_bad natural,fun _ ht good _ _ _ => integer_eighth ht good⟩

end MomentBridge
