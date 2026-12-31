/-
SPDX-License-Identifier: Apache-2.0
Actual occupied symbols and occupied pairs, without a balance or injectivity assumption.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A B : Type*} [Fintype U]

/-- Real cardinalities throughout, including the subtraction in a defect. -/
def count (X : Type*) [Fintype X] : ℝ := Fintype.card X

/-- Number of distinct values attained by a column. The codomain may be infinite. -/
def occupied (g : U → A) : ℝ := #(univ.image g)

def deficit (g : U → A) : ℝ := count U - occupied g

def joint (g : U → A) (h : U → B) (u : U) : A × B := (g u, h u)

def block (g : U → A) (u : U) : Finset U := univ.filter (fun v => g v = g u)

def mass (g : U → A) (u : U) : ℝ := #(block g u)

lemma occupied_le_rows (g : U → A) : occupied g ≤ count U := by
  unfold occupied count
  rw [Nat.cast_le]
  exact card_image_le.trans_eq card_univ

lemma occupied_le_symbols [Fintype A] (g : U → A) : occupied g ≤ count A := by
  unfold occupied count
  rw [Nat.cast_le]
  exact card_le_univ _

theorem deficit_nonneg (g : U → A) : 0 ≤ deficit g :=
  sub_nonneg.mpr (occupied_le_rows g)

lemma self_mem (g : U → A) (u : U) : u ∈ block g u := by simp [block]

lemma mem_block (g : U → A) (u v : U) : v ∈ block g u ↔ g v = g u := by
  simp [block]

lemma mass_pos (g : U → A) (u : U) : 0 < mass g u := by
  unfold mass
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨u,self_mem g u⟩)

/-- Charge each row one reciprocal block size. A nonempty block pays exactly one. -/
theorem reciprocal_sum (g : U → A) : ∑ u, (mass g u)⁻¹ = occupied g := by
  let w := fun a : A => ((#(univ.filter (fun u => g u = a)) : ℝ))⁻¹
  have cover : ∀ u ∈ (univ : Finset U), g u ∈ univ.image g :=
    fun u h => mem_image_of_mem g h
  change ∑ u, w (g u) = _
  rw [← sum_fiberwise_of_maps_to' cover w]
  calc
    _ = ∑ _ ∈ univ.image g, (1:ℝ) := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      rw [sum_const,nsmul_eq_mul]
      exact mul_inv_cancel₀ (mass_pos g u).ne'
    _ = _ := by simp [occupied]

/-- Sum over the other rows in the same block. -/
lemma same_block_sum (g : U → A) (u : U) (z : ℝ) :
    (∑ v, if u ≠ v ∧ g v = g u then z else 0) = (mass g u - 1) * z := by
  have h : univ.filter (fun v => u ≠ v ∧ g v = g u) = (block g u).erase u := by
    ext v
    simp [block,ne_comm]
  have one : 1 ≤ #(block g u) := card_pos.mpr ⟨u,self_mem g u⟩
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,card_erase_of_mem (self_mem g u),
    Nat.cast_sub one,Nat.cast_one]
  rfl

/-- The diagonal weight on a pair of different row indices in a single block. -/
def share (g : U → A) (u v : U) : ℝ :=
  if u ≠ v ∧ g v = g u then (mass g u)⁻¹ else 0

theorem defect_count (g : U → A) : ∑ u, ∑ v, share g u v = deficit g := by
  calc
    _ = ∑ u, (1 - (mass g u)⁻¹) := by
      apply sum_congr rfl
      intro u _
      unfold share
      rw [same_block_sum,sub_mul,mul_inv_cancel₀ (mass_pos g u).ne',one_mul]
    _ = _ := by
      rw [sum_sub_distrib,reciprocal_sum]
      simp [deficit,count]

theorem mass_joint_le (g : U → A) (h : U → B) (u : U) :
    mass (joint g h) u ≤ mass g u ∧ mass (joint g h) u ≤ mass h u := by
  unfold mass
  constructor
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    exact (mem_block g u v).mpr (congrArg Prod.fst ((mem_block _ _ _).mp hv))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    exact (mem_block h u v).mpr (congrArg Prod.snd ((mem_block _ _ _).mp hv))

theorem deficit_joint_self (g : U → A) : deficit (joint g g) = deficit g := by
  have e (u : U) : block (joint g g) u = block g u := by
    ext v
    simp [block,joint]
  unfold deficit
  simp only [← reciprocal_sum,mass,e]

end PairDefect
