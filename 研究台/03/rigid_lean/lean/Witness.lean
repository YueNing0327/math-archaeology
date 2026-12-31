/-
SPDX-License-Identifier: Apache-2.0
Sharpness already in three binary coordinates, and in every higher dimension.
-/
import Cube

open Finset Function
noncomputable section
namespace ProjectionEighth

abbrev Bits (n : ℕ) := Fin n → Bool

def exampleA (x : Bits 2) (z : Bool) : ℝ :=
  if x 0 then (if x 1 then (if z then 4 else 0) else 2)
  else (if x 1 then 3 else 1)

def exampleB (x : Bits 2) (z : Bool) : ℝ :=
  if x 0 then (if z then 3 else 1)
  else (if z then (if x 1 then 4 else 0) else 2)

theorem sum_bits_two {α : Type*} [AddCommMonoid α] (f : Bits 2 → α) :
    (∑ x, f x) = (f ![true,true] + f ![true,false]) +
      (f ![false,true] + f ![false,false]) := by
  let e : Bool × Bool ≃ Bits 2 :=
    ⟨fun p => ![p.1,p.2], fun x => (x 0,x 1), fun _ => rfl,
      fun _ => by funext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
  rfl

theorem example_faces : SameFaces exampleA exampleB := by
  constructor
  · intro x
    cases a : x 0 <;> cases b : x 1 <;> norm_num [exampleA,exampleB,a,b]
  · intro x i z
    fin_cases i <;> cases z <;> cases a : x 0 <;> cases b : x 1 <;>
      norm_num [exampleA,exampleB,update_apply,a,b]

theorem example_cells : cells exampleA = cells exampleB := by
  simp only [cells, sum_bits_two, exampleA, exampleB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Bool.false_eq_true, ite_false, ite_true]
  ac_rfl

theorem example_hits :
    total exampleA = 16 ∧ hits exampleA = 10 ∧ hits exampleB = 12 := by
  norm_num [total,hits,sum_bits_two,exampleA,exampleB,max_def]

variable {n : ℕ}

/-- The new input bit reverses the two responses instead of merely
copying a slice (copying need not preserve the new deletion marginal). -/
def extend (A : Table (Bits n)) (x : Bits (n+1)) (z : Bool) :=
  A (Fin.tail x) (if x 0 then !z else z)

theorem extend_faces {A B : Table (Bits n)} (h : SameFaces A B) :
    SameFaces (extend A) (extend B) := by
  constructor
  · intro x
    cases q : x 0
    · simpa [extend,q] using h.1 (Fin.tail x)
    · simpa [extend,q,add_comm] using h.1 (Fin.tail x)
  · intro x i z
    cases i using Fin.cases with
    | zero =>
      cases z <;> simpa [extend,add_comm] using h.1 (Fin.tail x)
    | succ j =>
      simpa only [extend, Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero j).symm]
        using h.2 (Fin.tail x) j (if x 0 then !z else z)

theorem extend_sum {α : Type*} [AddCommMonoid α] (A : Table (Bits n))
    (f : ℝ → ℝ → α) (hf : ∀ u v, f u v = f v u) :
    (∑ x, f (extend A x false) (extend A x true)) =
      (∑ x, f (A x false) (A x true)) + ∑ x, f (A x false) (A x true) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, extend, Fin.cons_zero, Fin.tail_cons,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false]
  congr 1
  exact sum_congr rfl (fun _ _ => hf _ _)

theorem extend_cells (A : Table (Bits n)) :
    cells (extend A) = cells A + cells A :=
  extend_sum (α := Multiset ℝ) A (fun u v => ({u} : Multiset ℝ) + ({v} : Multiset ℝ))
    (fun _ _ => add_comm _ _)

theorem extend_total (A : Table (Bits n)) :
    total (extend A) = total A + total A :=
  extend_sum A (·+·) add_comm

theorem extend_hits (A : Table (Bits n)) :
    hits (extend A) = hits A + hits A :=
  extend_sum A max max_comm

/-- Every number of visible keys from two bits onwards admits equality.
The hidden response contributes the final binary coordinate. -/
theorem sharp_all (k : ℕ) : ∃ A B : Table (Bits (2+k)),
    (∀ x z, 0 ≤ A x z) ∧ (∀ x z, 0 ≤ B x z) ∧
    SameFaces A B ∧ cells A = cells B ∧
    total A = 16*2^k ∧ hits A = 10*2^k ∧ hits B = 12*2^k ∧
    8 * |hits A - hits B| = total A := by
  induction k with
  | zero =>
    obtain ⟨t,a,b⟩ := example_hits
    refine ⟨exampleA,exampleB,?_,?_,example_faces,example_cells,?_⟩
    · intro x z
      unfold exampleA
      split_ifs <;> norm_num
    · intro x z
      unfold exampleB
      split_ifs <;> norm_num
    · norm_num [a,b,t]
  | succ k ih =>
    obtain ⟨A,B,hA,hB,hf,hc,t,a,b,e⟩ := ih
    refine ⟨extend A,extend B,fun _ _ => hA _ _,fun _ _ => hB _ _,extend_faces hf,?_,?_⟩
    · rw [extend_cells, extend_cells, hc]
    · rw [extend_total, extend_hits, extend_hits, pow_succ, ← e,
          show hits A + hits A - (hits B + hits B) =
            2 * (hits A - hits B) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      constructor
      · linarith only [t,e]
      exact ⟨by linarith only [a], by linarith only [b], by ring⟩

end ProjectionEighth
