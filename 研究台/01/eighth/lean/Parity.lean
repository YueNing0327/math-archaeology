/-
SPDX-License-Identifier: Apache-2.0
Alternating orientations of the two labels realize a row-wise trade on
the Boolean cube. This lifts the quadratic-moment extremizer to every cube.
-/
import SecondMoment

open Finset Function
noncomputable section
namespace ProjectionEighth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (x : ι → Bool) := ∑ i, if x i then (1:ℕ) else 0

theorem weight_flip (x : ι → Bool) (i : ι) :
    weight (update x i true) = weight (update x i false) + 1 := by
  have u (j : ι) : (if update x i true j then (1:ℕ) else 0) =
      (if update x i false j then (1:ℕ) else 0) + (if j = i then (1:ℕ) else 0) := by
    by_cases h : j = i <;> simp [h]
  simp only [weight,u,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

def checker (p q : (ι → Bool) → ℝ) (x : ι → Bool) (z : Bool) :=
  if weight x % 2 = 0 then (if z then q x else p x) else (if z then p x else q x)

omit [DecidableEq ι] in
theorem checker_aligned (p q : (ι → Bool) → ℝ) : Aligned (checker p q) p q := by
  intro i
  by_cases h : weight i % 2 = 0 <;> simp [checker,h]

theorem checker_faces (a b : (ι → Bool) → ℝ) (t : ℝ) :
    SameFaces (checker a (fun i => b i+t)) (checker (fun i => a i+t) b) := by
  constructor
  · intro x
    by_cases h : weight x % 2 = 0 <;> simp [checker,h] <;> ring
  · intro x i z
    by_cases h : weight (update x i false) % 2 = 0
    · have q : weight (update x i true) % 2 ≠ 0 := by rw [weight_flip]; omega
      cases z <;> simp [checker,h,q] <;> ring
    · have q : weight (update x i true) % 2 = 0 := by rw [weight_flip]; omega
      cases z <;> simp [checker,h,q] <;> ring

omit [DecidableEq ι] in
theorem checker_nonneg {a b : (ι → Bool) → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∀ i z, 0 ≤ checker a b i z := by
  intro i z
  unfold checker
  split_ifs <;> first | apply ha | apply hb

theorem cube_moment_sharp (hm : 2 ≤ Fintype.card (ι → Bool)) :
    ∃ A B : Table (ι → Bool), (∀ x z, 0 ≤ A x z) ∧ (∀ x z, 0 ≤ B x z) ∧
      SameFaces A B ∧ energy A = energy B ∧
      total A = 3 * (Fintype.card (ι → Bool) : ℝ) - 2 ∧
      hits A = 2 * (Fintype.card (ι → Bool) : ℝ) - 1 ∧
      hits B = 3 * (Fintype.card (ι → Bool) : ℝ) - 3 ∧
      (3 * (Fintype.card (ι → Bool) : ℝ) - 2) * |hits A - hits B| =
        (Fintype.card (ι → Bool) - (2:ℝ)) * total A := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm] at hn
  let e : (ι → Bool) ≃ Fin (n+2) := Fintype.equivFinOfCardEq hn
  obtain ⟨a,b,p,q,r,s,w,h⟩ := moment_sharp n
  let u (x : ι → Bool) := a (e x)
  let v (x : ι → Bool) := b (e x)
  have ha : ∀ i, 0 ≤ u i := fun i => (p (e i)).1
  have hb : ∀ i, 0 ≤ v i := fun i => (p (e i)).2
  refine ⟨checker u (fun i => v i+1),checker (fun i => u i+1) v,
    checker_nonneg ha (fun i => add_nonneg (hb i) zero_le_one),
    checker_nonneg (fun i => add_nonneg (ha i) zero_le_one) hb,
    checker_faces u v 1,?_,?_⟩
  · rw [(checker_aligned _ _).energy_eq,(checker_aligned _ _).energy_eq]
    change (∑ x, ((a (e x))^2 + (b (e x)+1)^2)) =
      ∑ x, ((a (e x)+1)^2 + (b (e x))^2)
    rw [Equiv.sum_comp e (fun i => (a i)^2 + (b i+1)^2),
        Equiv.sum_comp e (fun i => (a i+1)^2 + (b i)^2)]
    exact q
  · rw [(checker_aligned _ _).observables.2.2,
        (checker_aligned _ _).observables.2.1,(checker_aligned _ _).observables.2.1]
    simp only [u,v,← add_assoc]
    rw [Equiv.sum_comp e (fun i => a i+b i+1),Equiv.sum_comp e (fun i => max (a i) (b i+1)),
        Equiv.sum_comp e (fun i => max (a i+1) (b i)),hn]
    push_cast
    refine ⟨?_,?_,?_,h⟩
    · unfold mass at w
      linarith only [w]
    · unfold hitsA at r
      linarith only [r]
    · unfold hitsB at s
      linarith only [s]

end ProjectionEighth
