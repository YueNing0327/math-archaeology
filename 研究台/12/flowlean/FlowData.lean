/-
SPDX-License-Identifier: Apache-2.0
Legal cells only at the public interface.  This module turns the two
marginal equalities into conservation of a signed real table.
-/
import BalancedLaws
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped Classical
namespace RectangleTransfer.Flow
open Finset

variable {X Y : Type*} {E : X → Y → Prop}

/-- A value on a forbidden cell is never requested; zero padding is internal. -/
def atCell (f : Cell E → ℝ) (x : X) (c : Y) : ℝ :=
  if e : E x c then f ⟨(x,c),e⟩ else 0

theorem atCell_inside (f : Cell E → ℝ) {x c} (e : E x c) :
    atCell f x c = f ⟨(x,c),e⟩ := by simp [atCell,e]

theorem atCell_outside (f : Cell E → ℝ) {x c} (e : ¬E x c) :
    atCell f x c = 0 := by simp [atCell,e]

variable [Fintype X] [Fintype Y]

lemma legal_sum (f : Cell E → ℝ) :
    ∑ z, f z = ∑ c, ∑ x, atCell f x c := by
  let s : X × Y → Prop := fun p => E p.1 p.2
  let F : X × Y → ℝ := fun p => atCell f p.1 p.2
  have yes : ∑ z : {p // s p}, F z = ∑ z, f z := by
    apply sum_congr rfl
    intro z _
    exact atCell_inside f z.property
  have no : ∑ z : {p // ¬s p}, F z = 0 := by
    apply sum_eq_zero
    intro z _
    exact atCell_outside f z.property
  have e := Fintype.sum_subtype_add_sum_subtype s F
  rw [yes,no,add_zero,Fintype.sum_prod_type_right] at e
  exact e

theorem row_mass (P : Law E) (x : X) :
    rows P x = ∑ c, atCell P.mass x c := by
  unfold rows marginal
  rw [legal_sum]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ i, if i=x then atCell P.mass i c else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases e : E i c <;> simp [atCell,e]
    _ = _ := by simp

theorem col_mass (P : Law E) (c : Y) :
    cols P c = ∑ x, atCell P.mass x c := by
  unfold cols marginal
  rw [legal_sum,sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ j, if j=c then atCell P.mass x j else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases e : E x j <;> simp [atCell,e]
    _ = _ := by simp

def signed (P Q : Law E) (c : Y) (x : X) : ℝ :=
  atCell P.mass x c - atCell Q.mass x c

lemma signed_legal (P Q : Law E) {c x} (e : ¬E x c) :
    signed P Q c x = 0 := by simp [signed,atCell_outside _ e]

lemma signed_rows (P Q : Law E) (eq : rows P = rows Q) (x : X) :
    ∑ c, signed P Q c x = 0 := by
  simp only [signed,sum_sub_distrib,← row_mass,eq,sub_self]

lemma signed_cols (P Q : Law E) (eq : cols P = cols Q) (c : Y) :
    ∑ x, signed P Q c x = 0 := by
  simp only [signed,sum_sub_distrib,← col_mass,eq,sub_self]

def distance (P Q : Law E) : ℝ := (∑ z, |P.mass z - Q.mass z|) / 2

lemma distance_eq (P Q : Law E) :
    2 * distance P Q = ∑ c, ∑ x, |signed P Q c x| := by
  unfold distance
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),legal_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro x _
  by_cases e : E x c <;> simp [signed,atCell,e]

lemma distance_nonneg (P Q : Law E) : 0 ≤ distance P Q :=
  div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

lemma distance_le_one (P Q : Law E) : distance P Q ≤ 1 := by
  have e : (∑ z, |P.mass z - Q.mass z|) ≤ ∑ z, (P.mass z + Q.mass z) := by
    apply sum_le_sum
    intro z _
    simpa only [abs_of_nonneg (P.nonneg z),abs_of_nonneg (Q.nonneg z)] using
      abs_sub (P.mass z) (Q.mass z)
  rw [sum_add_distrib,P.total,Q.total] at e
  unfold distance
  linarith

theorem expectation_signed (P Q : Law E) (f : Cell E → ℝ) :
    expectation P f - expectation Q f = ∑ c, ∑ x, signed P Q c x * atCell f x c := by
  unfold expectation
  rw [← sum_sub_distrib,legal_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro x _
  by_cases e : E x c <;> simp [signed,atCell,e,sub_mul]

end RectangleTransfer.Flow
