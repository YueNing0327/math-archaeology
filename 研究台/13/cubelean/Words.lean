/-
SPDX-License-Identifier: Apache-2.0
The two-element fibers of the even words are forced by equality.
-/
import Flip

open Finset Function
noncomputable section
namespace CubeTest

variable {J : Type} [Fintype J]

def parity (w : J → Bool) : ℤ := ∏ j, if w j then -1 else 1

theorem parity_unit (w : J → Bool) : parity w = 1 ∨ parity w = -1 := by
  have e : parity w * parity w = 1 := by
    rw [parity, ← prod_mul_distrib]
    exact prod_eq_one fun j _ => by split <;> norm_num
  have h : (parity w - 1) * (parity w + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h|h
  · left; omega
  · right; omega

theorem parity_erase [DecidableEq J] (v w : J → Bool) (j : J)
    (e : parity v = parity w) (g : ∀ l, l ≠ j → v l = w l) : v = w := by
  let f := fun (u : J → Bool) l => if u l then (-1 : ℤ) else 1
  have d : (∏ l ∈ univ.erase j, f v l) = ∏ l ∈ univ.erase j, f w l :=
    prod_congr rfl fun l hl => by rw [show f v l = f w l by simp [f, g l (mem_erase.mp hl).1]]
  change (∏ l, f v l) = ∏ l, f w l at e
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (f w) (mem_univ j), d] at e
  have nz : (∏ l ∈ univ.erase j, f w l) ≠ 0 := prod_ne_zero_iff.mpr fun l _ => by
    simp only [f]; split <;> norm_num
  have a := mul_right_cancel₀ nz e
  ext l
  by_cases hl : l = j
  · subst l
    cases h : v j <;> cases h' : w j <;> simp [f, h, h'] at a <;> rfl
  · exact g l hl

namespace Replacement
variable [DecidableEq J] {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

structure Coding where
  v : I → J → Bool
  face : ∀ w : J → Bool, ∃ y : Point X,
    (∀ i j, i ∈ R.S j (y j) ↔ v i j = w j) ∧ R.err y = parity w

variable {R}
theorem Tight.coding [Nonempty J] (t : R.Tight) : Nonempty R.Coding := by
  obtain ⟨x,hx⟩ := t.double
  let v := fun (i : I) (j : J) => decide (i ∉ R.S j (x j))
  let d := fun (U : Finset J) (j : J) => decide (j ∈ U)
  have q (U : Finset J) : ∃ y : Point X,
      (∀ i j, i ∈ R.S j (y j) ↔ v i j = d U j) ∧ R.err y = (-1 : ℤ) ^ U.card := by
    induction U using Finset.induction_on with
    | empty => exact ⟨x, by simp [v,d], by simp [hx]⟩
    | @insert j U hj ih =>
      obtain ⟨y,hy,he⟩ := ih
      obtain ⟨b,hb,cb⟩ := t.flip y (by rw [he]; exact pow_ne_zero _ (by norm_num)) j
      refine ⟨update y j b, ?_, by rw [hb, he, card_insert_of_notMem hj, pow_succ]; ring⟩
      intro i l
      by_cases g : l = j
      · subst l
        rw [update_self, cb, mem_compl, hy]
        simp [d,hj]
      · rw [update_of_ne g, hy]
        simp [d,g]
  refine ⟨⟨v, fun w => ?_⟩⟩
  let U := univ.filter fun j => w j = true
  have e : d U = w := by ext j; simp [d,U]
  obtain ⟨y,hy,he⟩ := q U
  rw [e] at hy
  refine ⟨y,hy,?_⟩
  rw [parity, ← prod_filter, prod_const]
  exact he

namespace Coding
variable (C : R.Coding)

def group (w : J → Bool) : Finset I := univ.filter fun i => C.v i = w

omit [DecidableEq J] in
theorem group_size (w : J → Bool) : ((C.group w).card : ℤ) = 1 + parity w := by
  obtain ⟨y,hy,he⟩ := C.face w
  have d : R.common y = C.group w := by
    ext i
    simp only [common, group, mem_filter, mem_univ, true_and,hy]
    exact funext_iff.symm
  unfold err at he
  rw [d] at he
  omega

omit [DecidableEq J] in
theorem even (i : I) : parity (C.v i) = 1 := by
  have h : 0 < (C.group (C.v i)).card :=
    card_pos.mpr ⟨i, by simp [group]⟩
  have t := C.group_size (C.v i)
  rcases parity_unit (C.v i) with e|e <;> omega

theorem complete (j : J) {i u : I} (e : ∀ l, l ≠ j → C.v i l = C.v u l) :
    C.v i = C.v u :=
  parity_erase _ _ j ((C.even i).trans (C.even u).symm) e

omit [DecidableEq J] in
theorem pair {i u z : I} (a : C.v u = C.v i) (b : C.v z = C.v i)
    (hu : u ≠ i) (hz : z ≠ i) : u = z := by
  have e : (C.group (C.v i)).card = 2 := by
    have t := C.group_size (C.v i)
    rw [C.even] at t
    omega
  obtain ⟨r,s,_,rs⟩ := card_eq_two.mp e
  have h (l : I) (hl : C.v l = C.v i) : l = r ∨ l = s := by
    have q : l ∈ C.group (C.v i) := by simp [group,hl]
    simpa [rs] using q
  have h₁ := h i rfl
  have h₂ := h u a
  have h₃ := h z b
  grind

end Coding
end Replacement
end CubeTest
