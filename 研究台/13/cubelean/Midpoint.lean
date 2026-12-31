/-
SPDX-License-Identifier: Apache-2.0
Subtracting arbitrary constants from all factors of a tensor costs nothing
against a function centered along each individual coordinate.
-/
import AxisLaw

open Finset Function
noncomputable section
namespace CubeTest

variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}

abbrev Factors (X : J → Type) := ∀ j, X j → ℝ

def tensor (h : Factors X) (x : Point X) : ℝ := ∏ j, h j (x j)

def rest (h : Factors X) (j : J) (x : Point X) : ℝ :=
  ∏ l ∈ univ.erase j, h l (x l)

def shift (S : Finset J) (c : J → ℝ) (h : Factors X) : Factors X :=
  fun j a => h j a - if j ∈ S then c j else 0

def contrast (c : J → ℝ) (h : Factors X) : Factors X :=
  fun j a => 2 * h j a - c j

theorem tensor_split (h : Factors X) (j : J) (x : Point X) :
    tensor h x = h j (x j) * rest h j x :=
  (mul_prod_erase _ (fun l => h l (x l)) (mem_univ j)).symm

theorem rest_omits (h : Factors X) (j : J) : Omits j (rest h j) := by
  intro x a
  unfold rest
  exact prod_congr rfl fun l hl => by rw [update_of_ne (mem_erase.mp hl).1]

theorem shift_step (S : Finset J) {j : J} (hj : j ∉ S) (c : J → ℝ)
    (h : Factors X) (x : Point X) :
    tensor (shift S c h) x - tensor (shift (insert j S) c h) x =
      c j * rest (shift S c h) j x := by
  have d : rest (shift (insert j S) c h) j x = rest (shift S c h) j x := by
    unfold rest
    exact prod_congr rfl fun l hl => by simp [shift, (mem_erase.mp hl).1]
  rw [tensor_split _ j x, tensor_split (shift (insert j S) c h) j x, d, ← sub_mul]
  simp [shift, hj]

omit [DecidableEq J] in
theorem contrast_eq (c : J → ℝ) (h : Factors X) (x : Point X) :
    tensor (contrast c h) x = 2 ^ Fintype.card J *
      (∏ j, (h j (x j) - c j / 2)) := by
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by unfold contrast; ring

omit [DecidableEq J] in
theorem tensor_bound (h : Factors X) (r : J → ℝ) (bh : ∀ j a, |h j a| ≤ r j)
    (x : Point X) : |tensor h x| ≤ ∏ j, r j := by
  rw [tensor, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => bh j _

variable [∀ j, Fintype (X j)] {W : Axes X} {F : Point X → ℝ}

theorem corr_sub (G H : Point X → ℝ) :
    corr W F (fun x => G x - H x) = corr W F G - corr W F H := by
  unfold corr
  simp only [mul_sub, Law.sub]

theorem corr_smul (a : ℝ) (G : Point X → ℝ) :
    corr W F (fun x => a * G x) = a * corr W F G := by
  unfold corr
  rw [← Law.smul]
  exact congrArg _ (funext fun _ => by ring)

theorem corr_sum {I : Type} [Fintype I] (G : I → Point X → ℝ) :
    corr W F (fun x => ∑ i, G i x) = ∑ i, corr W F (G i) := by
  unfold corr
  simp only [mul_sum]
  exact Law.sum _ (fun i x => F x * G i x)

theorem corr_shift (z : Centered W F) (S : Finset J) (c : J → ℝ) (h : Factors X) :
    corr W F (tensor (shift S c h)) = corr W F (tensor h) := by
  induction S using Finset.induction_on with
  | empty => rw [show shift ∅ c h = h from by ext; simp [shift]]
  | @insert j S hj ih =>
    rw [← ih]
    symm
    apply sub_eq_zero.mp
    rw [← corr_sub, show (fun x => tensor (shift S c h) x -
      tensor (shift (insert j S) c h) x) = _ from funext (shift_step S hj c h),
      corr_smul, orthogonal z (rest_omits _ _), mul_zero]

theorem corr_contrast (z : Centered W F) (c : J → ℝ) (h : Factors X) :
    corr W F (tensor (contrast c h)) = 2 ^ Fintype.card J * corr W F (tensor h) := by
  have t : tensor (contrast c h) = fun x =>
      2 ^ Fintype.card J * tensor (shift univ (fun j => c j / 2) h) x := by
    ext x
    rw [contrast_eq]
    simp [shift, tensor]
  rw [t, corr_smul, corr_shift z]

/-- Lower-order terms may each lack a different coordinate. -/
theorem contrast_identity {I A : Type} [Fintype I] [Fintype A]
    (z : Centered W F)
    (L : A → Point X → ℝ) (o : ∀ a, ∃ j, Omits j (L a))
    (c : I → ℝ) (h : I → Factors X)
    (eqn : ∀ x, F x = (∑ a, L a x) + ∑ i, c i * tensor (h i) x)
    (d : I → J → ℝ) :
    2 ^ Fintype.card J * (joint W).E (fun x => F x ^ 2) =
      ∑ i, c i * corr W F (tensor (contrast (d i) (h i))) := by
  have vanish : corr W F (fun x => ∑ a, L a x) = 0 := by
    rw [corr_sum L]
    exact sum_eq_zero fun a _ => (o a).elim fun _ ha => orthogonal z ha
  have e : (joint W).E (fun x => F x ^ 2) =
      corr W F (fun x => ∑ a, L a x) + corr W F (fun x => ∑ i, c i * tensor (h i) x) := by
    simp only [corr, Law.E, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [eqn]
    ring
  rw [e, vanish, zero_add, corr_sum (fun i x => c i * tensor (h i) x),
    mul_sum]
  exact sum_congr rfl fun i _ => by rw [corr_smul, corr_contrast z]; ring

end CubeTest
