/-
SPDX-License-Identifier: Apache-2.0
Specialization to r² rows and the zero-defect cap on the number of columns.
-/
import PairBound

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype I]

lemma square_reduce {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    (s * (r^2-r)^2 / (r*(r^2-1)) - (r^2-r)) / (s-1) =
      r*(r-1)*(s-r-1) / ((r+1)*(s-1)) := by
  have p : 0 < r := zero_lt_one.trans hr
  have q : 0 < r^2-1 := by nlinarith only [hr,sq_nonneg (r-1)]
  have t : 0 < s-1 := sub_pos.mpr hs
  field_simp
  ring

lemma square_rows [Fintype A] (hm : Fintype.card U = (Fintype.card A)^2) :
    count U = (count A)^2 := by simp [count,hm]

theorem injective_deficit {g : U → A} (h : Function.Injective g) : deficit g = 0 := by
  simp [deficit,count,occupied,card_image_of_injective _ h]

variable (T : I → U → A)

theorem injective_mean
    (perfect : ∀ i j, i ≠ j → Function.Injective (joint (T i) (T j))) :
    meanDefect T = 0 := by
  have e : pairTotal T = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split
    · rfl
    next h => exact injective_deficit (perfect i j h)
  simp [meanDefect,e]

variable [Fintype A]

/-- At m = r² the defect is also the number of missing ordered symbol pairs. -/
theorem square_bound (hs : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A)
    (hm : Fintype.card U = (Fintype.card A)^2) :
    count A * (count A - 1) * (count I - count A - 1) /
      ((count A + 1) * (count I - 1)) ≤ meanDefect T := by
  have hs' : 1 < count I := Nat.one_lt_cast.mpr hs
  have hr' : 1 < count A := Nat.one_lt_cast.mpr hr
  have le : Fintype.card A ≤ Fintype.card U := by
    rw [hm,sq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h := pair_bound T hs hr le
  rw [square_rows hm] at h
  rw [← square_reduce hr' hs']
  exact (div_le_div_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hs'.le)).trans h

/-- The orthogonal-array cap. Two coordinate columns leave room for at most
    r−1 further columns with perfect pair projections. -/
theorem perfect_cap (hr : 2 ≤ Fintype.card A) (hm : Fintype.card U = (Fintype.card A)^2)
    (perfect : ∀ i j, i ≠ j → Function.Injective (joint (T i) (T j))) :
    Fintype.card I ≤ Fintype.card A + 1 := by
  by_contra bad
  have hs : 2 ≤ Fintype.card I := by omega
  have hs' : 1 < count I := Nat.one_lt_cast.mpr hs
  have hr' : 1 < count A := Nat.one_lt_cast.mpr hr
  have e : count A + 1 < count I := by
    unfold count
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_lt]
    exact lt_of_not_ge bad
  have pos : 0 < count I - count A - 1 := by linarith only [e]
  have h := square_bound T hs hr hm
  rw [injective_mean T perfect] at h
  have pr := zero_lt_one.trans hr'
  have qr := sub_pos.mpr hr'
  have qs := sub_pos.mpr hs'
  exact (not_le_of_gt (div_pos (mul_pos (mul_pos pr qr) pos)
    (mul_pos (add_pos pr zero_lt_one) qs))) h

end PairDefect
