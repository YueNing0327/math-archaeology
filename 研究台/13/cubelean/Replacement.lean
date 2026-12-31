/-
SPDX-License-Identifier: Apache-2.0
Each atom carries a subset of I. Old and new supports, including their types,
can be completely different. Matching of occurrences is a separate premise.
-/
import IntegerDual

open Finset Function
noncomputable section
namespace CubeTest

def bit {I : Type} [DecidableEq I] (i : I) (A : Finset I) : ℝ :=
  if i ∈ A then 1 else 0

theorem bit_bounds {I : Type} [DecidableEq I] (i : I) (A : Finset I) :
    0 ≤ bit i A ∧ bit i A ≤ 1 := by
  unfold bit
  split <;> norm_num

structure Replacement {J : Type} (I : Type) (X Y : J → Type)
    [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] where
  fresh : Axes X
  old : Axes Y
  S : ∀ j, X j → Finset I
  B : ∀ j, Y j → Finset I

namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def Matched : Prop := ∀ i j, (R.fresh j).E (fun a => bit i (R.S j a)) =
    (R.old j).E (fun b => bit i (R.B j b))

def common (x : Point X) : Finset I := univ.filter fun i => ∀ j, i ∈ R.S j (x j)

def returned (j : J) (x : Point X) (b : Y j) : Finset I :=
  univ.filter fun i => i ∈ R.B j b ∧ ∀ l ∈ univ.erase j, i ∈ R.S l (x l)

def err (x : Point X) : ℤ := ((R.common x).card : ℤ) - 1

def rollback (j : J) (x : Point X) (b : Y j) : ℝ :=
  ((R.returned j x b).card : ℝ) - 1

def H (i : I) : Factors X := fun j a => bit i (R.S j a)

/-- An even weaker premise than testing every proper subfamily. -/
def Once : Prop := ∀ j x b, (R.returned j x b).card = 1

def Fails : Prop := ∃ x, (R.common x).card ≠ 1

omit [DecidableEq J] in
theorem nonzero (h : R.Fails) : ∃ x, R.err x ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, sub_ne_zero.mpr (by exact_mod_cast hx)⟩

omit [DecidableEq J] in
theorem sum_formula (x : Point X) :
    realError R.err x = (∑ i, tensor (R.H i) x) - 1 := by
  simp [realError, err, common, tensor, H, bit, prod_boole, sum_boole]

theorem return_formula (j : J) (x : Point X) (b : Y j) :
    R.rollback j x b = (∑ i, bit i (R.B j b) * rest (R.H i) j x) - 1 := by
  unfold rollback returned
  rw [← sum_boole]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [rest, H, bit, prod_boole]
  by_cases hi : i ∈ R.B j b <;> simp [hi]

theorem transfer_gap (j : J) (x : Point X) :
    avg R.fresh j (realError R.err) x - (R.old j).E (R.rollback j x) =
    ∑ i, ((R.fresh j).E (R.H i j) - (R.old j).E (fun b => bit i (R.B j b))) *
      rest (R.H i) j x := by
  have a : (fun u => realError R.err (update x j u)) =
      fun u => (∑ i, R.H i j u * rest (R.H i) j x) - 1 := by
    funext u
    rw [R.sum_formula]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [tensor_split _ j, update_self, rest_omits _ _ x u]
  have b := funext (R.return_formula j x)
  rw [avg, a, b, Law.sub, Law.sub, Law.const, Law.const,
    Law.sum _ (fun i u => R.H i j u * rest (R.H i) j x),
    Law.sum _ (fun i u => bit i (R.B j u) * rest (R.H i) j x),
    sub_sub_sub_cancel_right, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Law.mul_const, Law.mul_const, sub_mul]

/-- Matching the one-label occurrence probabilities transfers the complete
conditional mean, without matching any correlations within a set. -/
theorem transfer (m : R.Matched) (j : J) (x : Point X) :
    avg R.fresh j (realError R.err) x = (R.old j).E (R.rollback j x) := by
  apply sub_eq_zero.mp
  rw [R.transfer_gap]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_left (sub_eq_zero.mpr (m i j)) _

theorem centered (m : R.Matched) (h : R.Once) : Centered R.fresh (realError R.err) := by
  intro j x
  rw [R.transfer m]
  have t : R.rollback j x = fun _ => 0 := by
    funext b
    simp [rollback, h j x b]
  rw [t, Law.const]

omit [DecidableEq J] in
theorem decomposition (x : Point X) : realError R.err x =
    (∑ _ : Unit, (-1 : ℝ)) + ∑ i, 1 * tensor (R.H i) x := by
  rw [R.sum_formula]
  simp [sub_eq_add_neg, add_comm]

/-- (3), valid under only the k single-axis rollback tests. -/
theorem order_bound [Nonempty J] (m : R.Matched) (h : R.Once) (bad : R.Fails) :
    2 ^ Fintype.card J ≤ Fintype.card I := by
  let j := Classical.arbitrary J
  have b := integer_duality R.fresh R.err (R.nonzero bad) (R.centered m h)
    (fun (_ : Unit) _ => -1) (fun _ => ⟨j, fun _ _ => rfl⟩)
    (fun _ => 1) R.H R.decomposition (fun i l a => bit_bounds i (R.S l a))
  have t : (2 : ℝ) ^ Fintype.card J ≤ Fintype.card I := by simpa using b.1.trans b.2
  exact_mod_cast t

end Replacement
end CubeTest
