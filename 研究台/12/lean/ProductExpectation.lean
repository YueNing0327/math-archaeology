/-
SPDX-License-Identifier: Apache-2.0
From exact detection of legal four-corner tests to a quantitative product bound.
-/
import BalancedLaws

namespace RectangleTransfer
noncomputable section
open Finset
open scoped Classical

variable {X Y Z : Type*} {E : X → Y → Prop}

/-- A cut that separates its two arguments has jump exactly one. -/
theorem bit_jump {a : Z → ℝ} (ha : Bit a) (x y : Z) (h : a x - a y ≠ 0) :
    |a x - a y| = 1 := by
  have idemp (z : Z) : a z ^ 2 = a z := by
    rcases ha z with hz|hz <;> rw [hz] <;> simp
  have cube : (a x - a y) ^ 3 = a x - a y := by
    have identity : (a x - a y)^3 - (a x - a y) =
        (a x + 1 - 3*a y)*(a x^2-a x) - (a y + 1 - 3*a x)*(a y^2-a y) := by ring
    rw [idemp x, idemp y, sub_self, sub_self, mul_zero, mul_zero, sub_zero] at identity
    exact sub_eq_zero.mp identity
  have eq : (a x - a y) ^ 2 = 1 := by
    apply mul_right_cancel₀ h
    rw [one_mul, ← pow_succ]
    exact cube
  have e : |a x - a y| ^ 2 = 1 := (sq_abs _).trans eq
  nlinarith [abs_nonneg (a x - a y)]

theorem cut_jump (b : Box E) {u : X → ℝ} {v : Y → ℝ} (hu : Bit u) (hv : Bit v)
    (h : delta b (prodRead E u v) ≠ 0) :
    |delta b (prodRead E u v)| = 1 := by
  rw [delta_product] at h ⊢
  have hx : u b.i - u b.i' ≠ 0 := fun he => h (by rw [he,zero_mul])
  have hy : v b.j - v b.j' ≠ 0 := fun he => h (by rw [he,mul_zero])
  rw [abs_mul,bit_jump hu _ _ hx,bit_jump hv _ _ hy,one_mul]

variable [Fintype X] [Fintype Y] (P Q : Law E) (B : Finset (Box E))

/-- The qualitative hypothesis, for all real readings on allowed cells only. -/
def Detects : Prop :=
  ∀ f : Cell E → ℝ, (∀ b ∈ B, delta b f = 0) → expectation P f = expectation Q f

/-- If a rectangle has nonzero imbalance, at least one legal test sees a full unit jump. -/
theorem rectangle_test (hr : rows P = rows Q) (hc : cols P = cols Q)
    (hb : Detects P Q B) {u : X → ℝ} {v : Y → ℝ} (hu : Bit u) (hv : Bit v) :
    |gap P Q u v| ≤ (1:ℝ)/2 * ∑ b ∈ B, |delta b (prodRead E u v)| := by
  by_cases h : ∀ b ∈ B, delta b (prodRead E u v) = 0
  · rw [gap,hb _ h,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => abs_nonneg _)
  · push Not at h
    obtain ⟨b,mem,hne⟩ := h
    have hsum : 1 ≤ ∑ b ∈ B, |delta b (prodRead E u v)| := by
      rw [← cut_jump b hu hv hne]
      exact single_le_sum (f := fun t => |delta t (prodRead E u v)|) (fun t _ => abs_nonneg _) mem
    exact (rectangle P Q hr hc hu hv).trans (le_mul_of_one_le_right (by norm_num) hsum)

/-- Extend from the row bits to arbitrary row values with a fixed column bit. -/
theorem one_axis (hr : rows P = rows Q) (hc : cols P = cols Q)
    (hb : Detects P Q B) (u : X → ℝ) {v : Y → ℝ} (hv : Bit v) :
    |gap P Q u v| ≤ (1:ℝ)/2 * ∑ b ∈ B, |delta b (prodRead E u v)| := by
  let c : Box E → ℝ := fun b => 1/2 * |v b.j - v b.j'|
  have cost (a : X → ℝ) :
      (1:ℝ)/2 * ∑ b ∈ B, |delta b (prodRead E a v)| = variation B Box.i Box.i' c a := by
    rw [mul_sum,variation]
    refine sum_congr rfl (fun b _ => ?_)
    rw [delta_product,abs_mul]
    unfold c
    ring
  rw [cost]
  refine layers (fun a => gap P Q a v) B Box.i Box.i' c (constant_left P Q hc v)
    (add_scale_left P Q v) ?_ u
  intro a ha
  rw [← cost]
  exact rectangle_test P Q B hr hc hb ha hv

/-- Main theorem. The relation, the laws, the fixed test set and both factors
    are arbitrary. No value restrictions, support sizes or nonempty-test premise. -/
theorem product_bound (hr : rows P = rows Q) (hc : cols P = cols Q)
    (hb : ∀ f : Cell E → ℝ, (∀ b ∈ B, delta b f = 0) → expectation P f = expectation Q f)
    (u : X → ℝ) (v : Y → ℝ) :
    |expectation P (prodRead E u v) - expectation Q (prodRead E u v)| ≤
      (1:ℝ)/2 * ∑ b ∈ B, |delta b (prodRead E u v)| := by
  let c : Box E → ℝ := fun b => 1/2 * |u b.i - u b.i'|
  have cost (a : Y → ℝ) :
      (1:ℝ)/2 * ∑ b ∈ B, |delta b (prodRead E u a)| = variation B Box.j Box.j' c a := by
    rw [mul_sum,variation]
    refine sum_congr rfl (fun b _ => ?_)
    rw [delta_product,abs_mul]
    unfold c
    ring
  rw [cost]
  refine layers (gap P Q u) B Box.j Box.j' c (constant_right P Q hr u)
    (add_scale_right P Q u) ?_ v
  intro a ha
  rw [← cost]
  exact one_axis P Q B hr hc hb u ha

/-- A uniform bound on the listed four-corner differences, including an empty list. -/
theorem product_uniform (hr : rows P = rows Q) (hc : cols P = cols Q)
    (hb : Detects P Q B) (u : X → ℝ) (v : Y → ℝ) (M : ℝ)
    (hm : ∀ b ∈ B, |delta b (prodRead E u v)| ≤ M) :
    |expectation P (prodRead E u v) - expectation Q (prodRead E u v)| ≤
      (B.card : ℝ)/2 * M := by
  refine (product_bound P Q B hr hc hb u v).trans ?_
  have he := sum_le_sum hm
  calc
    _ ≤ (1:ℝ)/2 * ∑ _b ∈ B, M := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The actual maximum version for nonempty B. -/
theorem product_max (hr : rows P = rows Q) (hc : cols P = cols Q)
    (hb : Detects P Q B) (u : X → ℝ) (v : Y → ℝ) (hne : B.Nonempty) :
    |expectation P (prodRead E u v) - expectation Q (prodRead E u v)| ≤
      (B.card : ℝ)/2 * B.sup' hne (fun b => |delta b (prodRead E u v)|) :=
  product_uniform P Q B hr hc hb u v _ (fun _ h =>
    le_sup' (fun b => |delta b (prodRead E u v)|) h)

end
end RectangleTransfer
