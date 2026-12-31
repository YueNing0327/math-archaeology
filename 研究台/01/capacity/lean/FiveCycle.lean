/-
SPDX-License-Identifier: Apache-2.0
For the conflict pentagon every decoder fits at most two rows, since
five half-weight conflict pairs cost 5/2. Three decoders are sufficient.
-/
import FractionalCapacity

open Finset
open scoped Classical
noncomputable section
namespace FractionalCapacity.FiveCycle

abbrev X := Fin 5
def row (i : X) : Sample X := {(i, true), (i+1, false)}
def rows : Family X := univ.image row
def edge (i : X) : Family X := {row i, row (i-1)}

theorem row_card (i : X) : (row i).card = 2 := by simp [row]

theorem rows_card : rows.card = 5 := by
  have inj : Function.Injective row := by
    intro i j he
    have hm : (i,true) ∈ row j := he ▸ (show (i,true) ∈ row i by simp [row])
    simpa [row] using hm
  rw [rows, card_image_of_injective _ inj]
  simp [X]

theorem edge_conflict (i : X) (S : Sample X) (hS : S ∈ edge i)
    (R : Sample X) (hR : R ∈ edge i) (hne : S ≠ R) : Conflict S R := by
  simp only [edge,mem_insert,mem_singleton] at hS hR
  rcases hS with rfl|rfl <;> rcases hR with rfl|rfl
  · exact (hne rfl).elim
  · exact ⟨i,true,false,by simp [row],by simp [row],by decide⟩
  · exact ⟨i,false,true,by simp [row],by simp [row],by decide⟩
  · exact (hne rfl).elim

def half (T : Sample X) : Cover rows T where
  s := 5
  C := edge
  w := fun _ => 1/2
  clique := edge_conflict
  nonneg := fun _ => by norm_num
  cover := by
    intro S hS _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := {i,i+1}) ?_)
    · rw [sum_insert (by simp),sum_singleton]
      norm_num [edge]
    · intro j
      split <;> norm_num

theorem half_bound (T : Sample X) : (half T).bound = 2 := by
  change ⌊∑ _ : Fin 5, (1:ℚ)/2⌋₊ = 2
  norm_num [Finset.sum_const, nsmul_eq_mul]

theorem at_most_two (f : X → Bool) : (wins rows ∅ f).card ≤ 2 :=
  (wins_le (half ∅) f).trans_eq (half_bound _)

/-- The same arithmetic from the exact-key bridge bounds the concept class. -/
theorem at_least_three (H : Set (X → Bool)) (h : ∀ S ∈ rows, ∃ f ∈ H, Fits f S) :
    3 ≤ size H := by
  have hv : ∀ S ∈ rows, (∃ f ∈ H, Fits f S) ∧ S.card = 2 := by
    intro S hS
    refine ⟨h S hS,?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact row_card i
  have lb := (class_bound H 2 0 rows hv (fun T _ => half T)).1
  simp [budget,half_bound,keys,rows_card] at lb
  omega

/-- Any side alphabet, if it receives only the empty key, needs size ≥ 3. -/
theorem side_lower (r : ℕ) (d : Fin r → X → Bool)
    (serve : ∀ S ∈ rows, ∃ j, Fits (d j) S) : 3 ≤ r := by
  have lb := menu_bound rows {∅} (fun _ => r) (fun T _ => half T)
    (fun _ => d) (fun S hS => ⟨∅, mem_singleton_self _, empty_subset _, serve S hS⟩)
  simp [half_bound, rows_card] at lb
  omega

/-- Rows 0,2 share a decoder, as do 1,3; the last decoder serves row 4. -/
def decoder (j : Fin 3) (x : X) : Bool :=
  decide ((j = 0 ∧ (x = 0 ∨ x = 2)) ∨ (j = 1 ∧ (x = 1 ∨ x = 3)) ∨ (j = 2 ∧ x = 4))

theorem side_upper : ∀ S ∈ rows, ∃ j, Fits (decoder j) S := by
  intro S hS
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  have all : ∀ u : X, ∃ j, decoder j u = true ∧ decoder j (u+1) = false := by decide
  obtain ⟨j,h₁,h₂⟩ := all i
  refine ⟨j,?_⟩
  intro x b hx
  simp only [row,mem_insert,mem_singleton,Prod.mk.injEq] at hx
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h₁
  · exact h₂

theorem sharp : IsLeast {r : ℕ | ∃ d : Fin r → X → Bool, ∀ S ∈ rows, ∃ j, Fits (d j) S} 3 :=
  ⟨⟨decoder,side_upper⟩, fun r ⟨d,hd⟩ => side_lower r d hd⟩

end FractionalCapacity.FiveCycle
