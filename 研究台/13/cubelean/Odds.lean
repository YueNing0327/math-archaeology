/-
SPDX-License-Identifier: Apache-2.0
Identifiability of a multiset of ratios from its normalized integer moments.
A two-sided finite bound also works at ratio 1, without isolating fair bits.
-/
import AxisLaw
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

open Finset Function
noncomputable section
namespace CubeTest

namespace Bias
variable {J K : Type}

theorem envelope (x : ℝ) (pos : 0 ≤ x) (cap : x ≤ 1) (n : ℕ) :
    (1 + x)^n ≤ 1 + (2^n - 1) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (0 : ℝ) ≤ 2^n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [pow_succ, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x)).trans
    linarith only [mul_nonneg h (mul_nonneg pos (sub_nonneg.mpr cap))]

theorem max_dominates (A : Finset J) (B : Finset K) (x : J → ℝ) (y : K → ℝ)
    (h : ∀ s : ℕ, (∏ j ∈ A, (1 + x j ^ s)) = ∏ j ∈ B, (1 + y j ^ s))
    (pos : ∀ j, 0 < x j) (cap : ∀ j, x j ≤ 1) (py : ∀ j, 0 < y j)
    (i : J) (hi : ∀ j ∈ A, x j ≤ x i) (l : K) (hl : l ∈ B) :
    y l ≤ x i := by
  classical
  by_contra! hn
  have r : 1 < y l / x i := (one_lt_div (pos i)).mpr hn
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((2:ℝ)^A.card-1) r
  rw [div_pow,lt_div_iff₀ (pow_pos (pos i) _)] at hs
  have hh : 1 + y l ^ s ≤ 1 + (2^A.card - 1) * x i ^ s := by
    calc
      _ ≤ ∏ j ∈ B, (1+y j^s) := by
        rw [← mul_prod_erase _ _ hl]
        apply le_mul_of_one_le_right (by have := py l; positivity)
        exact one_le_prod₀ fun j _ => le_add_of_nonneg_right (pow_pos (py j) s).le
      _ = ∏ j ∈ A, (1+x j^s) := (h s).symm
      _ ≤ ∏ _ ∈ A, (1+x i^s) := by
        apply prod_le_prod₀ (fun j _ => by have := pos j; positivity)
        exact fun j hj => add_le_add_right (pow_le_pow_left₀ (pos j).le (hi j hj) s) _
      _ ≤ _ := by
        rw [prod_const]
        exact envelope _ (pow_pos (pos i) _).le (pow_le_one₀ (pos i).le (cap i)) _
  linarith

/-- Recovery of all multiplicities; n=0 forces equal cardinalities. -/
theorem recover (x : J → ℝ) (y : K → ℝ)
    (px : ∀ j, 0 < x j) (cx : ∀ j, x j ≤ 1)
    (py : ∀ j, 0 < y j) (cy : ∀ j, y j ≤ 1)
    (A : Finset J) (B : Finset K)
    (h : ∀ s : ℕ, (∏ j ∈ A, (1 + x j ^ s)) = ∏ j ∈ B, (1 + y j ^ s))
    (r : ℝ) :
    (A.filter (fun j => x j = r)).card = (B.filter (fun j => y j = r)).card := by
  classical
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    have eq : A.card = B.card := by
      have e := h 0
      simp only [pow_zero,prod_const] at e
      exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<1+1)).injective e
    by_cases t : A.Nonempty
    · have q : B.Nonempty := card_pos.mp (eq ▸ card_pos.mpr t)
      obtain ⟨i,hi,hmax⟩ := exists_max_image A x t
      obtain ⟨l,hl,hmax'⟩ := exists_max_image B y q
      have e : x i = y l :=
        (max_dominates B A y x (fun n => (h n).symm) py cy px l hmax' i hi).antisymm
          (max_dominates A B x y h px cx py i hmax l hl)
      have step (n : ℕ) : (∏ j ∈ A.erase i, (1 + x j ^ n)) =
          ∏ j ∈ B.erase l, (1 + y j ^ n) := by
        have g := h n
        rw [← prod_erase_mul _ _ hi, ← prod_erase_mul B _ hl, e] at g
        exact mul_right_cancel₀ (by have := py l; positivity : 1 + y l ^ n ≠ 0) g
      have z := ih _ (erase_ssubset hi) _ step
      rw [card_filter, card_filter] at z ⊢
      rw [← sum_erase_add A _ hi, ← sum_erase_add B _ hl, z, e]
    · have a := not_nonempty_iff_eq_empty.mp t
      have b := card_eq_zero.mp (eq.symm.trans (by rw [a,card_empty]))
      simp [a,b]

end Bias
end CubeTest
