/-
SPDX-License-Identifier: Apache-2.0
Probability laws live directly on the allowed relation. No mass or reading
is ever required at a forbidden cell.
-/
import ThresholdChain

namespace RectangleTransfer
noncomputable section
open Finset
open scoped Classical

variable {X Y Z : Type*}

/-- The allowed cells. -/
abbrev Cell (E : X → Y → Prop) := {p : X × Y // E p.1 p.2}

/-- Four legal cells. Distinctness is not required, so redundant tests are allowed. -/
structure Box (E : X → Y → Prop) where
  i : X
  i' : X
  j : Y
  j' : Y
  nw : E i j
  ne : E i j'
  sw : E i' j
  se : E i' j'

variable {E : X → Y → Prop}

/-- The signed four-corner difference; the final inequalities use its magnitude. -/
def delta (b : Box E) (f : Cell E → ℝ) : ℝ :=
  f ⟨(b.i,b.j),b.nw⟩ - f ⟨(b.i,b.j'),b.ne⟩ -
  f ⟨(b.i',b.j),b.sw⟩ + f ⟨(b.i',b.j'),b.se⟩

def prodRead (E : X → Y → Prop) (u : X → ℝ) (v : Y → ℝ) (z : Cell E) : ℝ :=
  u z.val.1 * v z.val.2

theorem delta_product (b : Box E) (u : X → ℝ) (v : Y → ℝ) :
    delta b (prodRead E u v) = (u b.i - u b.i') * (v b.j - v b.j') := by
  unfold delta prodRead
  ring

variable [Fintype X] [Fintype Y]

structure Law (E : X → Y → Prop) where
  mass : Cell E → ℝ
  nonneg : ∀ z, 0 ≤ mass z
  total : ∑ z, mass z = 1

def expectation (P : Law E) (f : Cell E → ℝ) : ℝ :=
  ∑ z, P.mass z * f z

def marginal (P : Law E) (g : Cell E → Z) (a : Z) : ℝ :=
  ∑ z, if g z = a then P.mass z else 0

def rows (P : Law E) := marginal P (fun z => z.val.1)
def cols (P : Law E) := marginal P (fun z => z.val.2)

/-- The only linear functional to which the layer lemma will be applied. -/
def gap (P Q : Law E) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  expectation P (prodRead E u v) - expectation Q (prodRead E u v)

variable (P Q : Law E)

theorem expectation_marginal [Fintype Z] (g : Cell E → Z) (f : Z → ℝ) :
    expectation P (fun z => f (g z)) = ∑ a, marginal P g a * f a := by
  unfold marginal expectation
  simp only [sum_mul]
  rw [sum_comm]
  exact (sum_congr rfl fun z _ => by simp [ite_mul]).symm

theorem constant_left (hr : cols P = cols Q) (v : Y → ℝ) (t : ℝ) :
    gap P Q (fun _ => t) v = 0 := by
  change expectation P (fun z => t * v z.val.2) - expectation Q (fun z => t * v z.val.2) = 0
  rw [expectation_marginal P (fun z => z.val.2) (fun y => t * v y),
      expectation_marginal Q (fun z => z.val.2) (fun y => t * v y)]
  unfold cols at hr
  rw [hr,sub_self]

theorem constant_right (hc : rows P = rows Q) (u : X → ℝ) (t : ℝ) :
    gap P Q u (fun _ => t) = 0 := by
  change expectation P (fun z => u z.val.1 * t) - expectation Q (fun z => u z.val.1 * t) = 0
  rw [expectation_marginal P (fun z => z.val.1) (fun x => u x * t),
      expectation_marginal Q (fun z => z.val.1) (fun x => u x * t)]
  unfold rows at hc
  rw [hc,sub_self]

theorem add_scale_left (v : Y → ℝ) (u u' : X → ℝ) (t : ℝ) :
    gap P Q (fun x => u x + t * u' x) v = gap P Q u v + t * gap P Q u' v := by
  unfold gap expectation prodRead
  rw [mul_sub, sub_add_sub_comm]
  simp only [mul_sum, ← sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem add_scale_right (u : X → ℝ) (v v' : Y → ℝ) (t : ℝ) :
    gap P Q u (fun y => v y + t * v' y) = gap P Q u v + t * gap P Q u v' := by
  unfold gap expectation prodRead
  rw [mul_sub, sub_add_sub_comm]
  simp only [mul_sum, ← sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem center (hr : rows P = rows Q) (hc : cols P = cols Q) (u : X → ℝ) (v : Y → ℝ) :
    gap P Q (fun x => u x - 1/2) (fun y => v y - 1/2) = gap P Q u v := by
  have h₁ := add_scale_left P Q (fun y => v y - 1/2) u (fun _ => 1/2) (-1)
  rw [constant_left P Q hc,mul_zero,add_zero] at h₁
  have h₂ := add_scale_right P Q u v (fun _ => 1/2) (-1)
  rw [constant_right P Q hr,mul_zero,add_zero] at h₂
  simp only [neg_one_mul,← sub_eq_add_neg] at h₁ h₂
  exact h₁.trans h₂

theorem expectation_bound (f : Cell E → ℝ) {c : ℝ} (hf : ∀ z, |f z| ≤ c) :
    |expectation P f| ≤ c := by
  calc
    _ ≤ ∑ z, |P.mass z * f z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, P.mass z * c := by
      refine sum_le_sum (fun z _ => ?_)
      rw [abs_mul,abs_of_nonneg (P.nonneg z)]
      exact mul_le_mul_of_nonneg_left (hf z) (P.nonneg z)
    _ = c := by rw [← sum_mul,P.total,one_mul]

theorem half_bit {u : Z → ℝ} (hu : Bit u) (x : Z) : |u x - 1/2| = (1:ℝ)/2 := by
  rcases hu x with r|r <;> rw [r] <;> norm_num

/-- A balanced pair of probability laws differs on any rectangle by at most 1/2. -/
theorem rectangle (hr : rows P = rows Q) (hc : cols P = cols Q)
    {u : X → ℝ} {v : Y → ℝ} (hu : Bit u) (hv : Bit v) :
    |gap P Q u v| ≤ (1:ℝ)/2 := by
  let f := prodRead E (fun x => u x - 1/2) (fun y => v y - 1/2)
  have hf (z : Cell E) : |f z| ≤ (1:ℝ)/4 := by
    unfold f prodRead
    rw [abs_mul,half_bit hu,half_bit hv]
    norm_num
  rw [← center P Q hr hc u v]
  exact (abs_sub _ _).trans ((add_le_add (expectation_bound P f hf)
    (expectation_bound Q f hf)).trans (by norm_num))

end
end RectangleTransfer
