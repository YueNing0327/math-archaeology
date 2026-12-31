/-
SPDX-License-Identifier: Apache-2.0
Double count a selected set with an ordered pair of its marked columns.
No numerical enumeration is involved.
-/
import PairMoment
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {I : Type*} [Fintype I]

def marked (Y : Finset I) (w : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ∈ Y ∧ j ∈ Y ∧ i ≠ j then w i j else 0

lemma marked_eq (Y : Finset I) (w : I → I → ℝ) :
    marked Y w = off (fun i j : Y => w i.val j.val) := by
  let g := fun i j => if i = j then (0:ℝ) else w i j
  have cut : (∑ i ∈ Y, ∑ j ∈ Y, g i j) =
      ∑ i, if i ∈ Y then (∑ j, if j ∈ Y then g i j else 0) else 0 := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  calc
    _ = ∑ i ∈ Y, ∑ j ∈ Y, g i j := by
      rw [cut]
      apply sum_congr rfl
      intro i _
      by_cases a : i ∈ Y
      · rw [ite_eq_left a]
        apply sum_congr rfl
        intro j _
        by_cases b : j ∈ Y <;> by_cases e : i = j <;> simp [a,b,e,g]
      · simp [a]
    _ = _ := by
      rw [sum_subtype Y (p:=fun i => i ∈ Y) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro i _
      rw [sum_subtype Y (p:=fun i => i ∈ Y) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro j _
      by_cases e : i = j
      · simp [g,e]
      · simp [g,e,show i.val ≠ j.val from fun h => e (Subtype.ext h)]

lemma marked_constant (Y : Finset I) (k : ℝ) :
    marked Y (fun _ _ => k) = (#Y:ℝ)*((#Y:ℝ)-1)*k := by
  rw [marked_eq]
  have e : count Y = (#Y:ℝ) := by simp [count]
  rw [← e,← off_one]
  unfold off
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  split <;> simp

def layer (n : ℕ) : Finset (Finset I) := powersetCard n univ

lemma in_layer (n : ℕ) (P : Finset I) : P ∈ layer n ↔ #P = n := by
  simp [layer,mem_powersetCard]

/-- Give each ordered pair outside P the weight of its augmented set. -/
def extend (P : Finset I) (w : Finset I → ℝ) : ℝ :=
  marked Pᶜ (fun i j => w (insert i (insert j P)))

def source (n : ℕ) : Finset (Finset I × I × I) :=
  ((layer n) ×ˢ (univ ×ˢ univ)).filter fun t =>
    t.2.1 ∈ t.1ᶜ ∧ t.2.2 ∈ t.1ᶜ ∧ t.2.1 ≠ t.2.2

def target (n : ℕ) : Finset (Finset I × I × I) :=
  ((layer (n+2)) ×ˢ (univ ×ˢ univ)).filter fun t =>
    t.2.1 ∈ t.1 ∧ t.2.2 ∈ t.1 ∧ t.2.1 ≠ t.2.2

lemma source_mem (n : ℕ) (P : Finset I) (i j : I) :
    (P,i,j) ∈ source n ↔ #P = n ∧ i ∉ P ∧ j ∉ P ∧ i ≠ j := by
  simp [source,in_layer]

lemma target_mem (n : ℕ) (P : Finset I) (i j : I) :
    (P,i,j) ∈ target n ↔ #P = n+2 ∧ i ∈ P ∧ j ∈ P ∧ i ≠ j := by
  simp [target,in_layer]

theorem marking_bijection (n : ℕ) (w : Finset I → ℝ) :
    (∑ t ∈ source n, w (insert t.2.1 (insert t.2.2 t.1))) =
      ∑ t ∈ target n, w t.1 := by
  refine sum_bij'
    (fun t _ => (insert t.2.1 (insert t.2.2 t.1), t.2.1, t.2.2))
    (fun t _ => ((t.1.erase t.2.1).erase t.2.2, t.2.1, t.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P,i,j⟩ h
    obtain ⟨c,a,b,d⟩ := (source_mem n P i j).mp h
    apply (target_mem _ _ _ _).mpr
    exact ⟨by rw [card_insert_of_notMem (by simp [d,a]),card_insert_of_notMem b,c],
      by simp,by simp,d⟩
  · rintro ⟨P,i,j⟩ h
    obtain ⟨c,a,b,d⟩ := (target_mem n P i j).mp h
    apply (source_mem _ _ _ _).mpr
    have q : j ∈ P.erase i := mem_erase.mpr ⟨d.symm,b⟩
    exact ⟨by rw [card_erase_of_mem q,card_erase_of_mem a,c]; omega,by simp,by simp,d⟩
  · rintro ⟨P,i,j⟩ h
    obtain ⟨_,a,b,d⟩ := (source_mem n P i j).mp h
    have q : i ∉ insert j P := by simp [d,a]
    simp only [erase_insert q,erase_insert b]
  · rintro ⟨P,i,j⟩ h
    obtain ⟨_,a,b,d⟩ := (target_mem n P i j).mp h
    have q : j ∈ P.erase i := mem_erase.mpr ⟨d.symm,b⟩
    simp only [insert_erase q,insert_erase a]
  · intro t _
    rfl

theorem marked_sum (n : ℕ) (w : Finset I → ℝ) :
    (∑ P ∈ layer n, extend P w) = (((n:ℝ)+2)*((n:ℝ)+1)) * ∑ Q ∈ layer (n+2), w Q := by
  have e := marking_bijection n w
  unfold source target at e
  simp only [sum_filter,sum_product] at e
  refine e.trans ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro Q h
  have q := (in_layer _ _).mp h
  change marked Q (fun _ _ => w Q) = _
  rw [marked_constant,q]
  push_cast
  ring

/-- Transferring a bound proved for each prefix to the uniform larger-set average.
    Applying the same identity to the constant function avoids a binomial ratio. -/
theorem move_two {n : ℕ} (L : ℝ) (w : Finset I → ℝ)
    (hyp : ∀ P ∈ layer n, L * extend P (fun _ => 1) ≤ extend P w) :
    L * (#(layer (I:=I) (n+2)) : ℝ) ≤ ∑ Q ∈ layer (n+2), w Q := by
  have e := sum_le_sum hyp
  rw [← mul_sum,marked_sum,marked_sum,sum_const,nsmul_eq_mul,mul_one] at e
  have p : 0 < ((n:ℝ)+2)*((n:ℝ)+1) := by positivity
  rw [mul_left_comm L] at e
  exact (mul_le_mul_iff_right₀ p).mp e

end PairDefect
