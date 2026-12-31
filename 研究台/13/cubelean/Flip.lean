/-
SPDX-License-Identifier: Apache-2.0
Every nonzero cell admits a sign-reversing flip on each coordinate.
The flip complements the entire set of labels, not just its intersection.
-/
import Equality

open Finset Function
noncomputable section
namespace CubeTest

theorem opposite {A : Type} [Fintype A] (p : Law A) (f : A → ℝ)
    (mean : p.E f = 0) (unit : ∀ a, f a = 0 ∨ f a = 1 ∨ f a = -1)
    (a : A) (nz : f a ≠ 0) : ∃ b, f b = -f a := by
  by_contra! h
  have nn (b : A) : 0 ≤ f a * f b := by
    have u := h b
    rcases unit a with ha|ha|ha <;> rcases unit b with hb|hb|hb <;>
      norm_num [ha,hb] at u <;> norm_num [ha,hb]
  have ps := p.positive nn ⟨a, mul_self_pos.mpr nz⟩
  rw [Law.smul, mean, mul_zero] at ps
  exact (lt_irrefl _ ps)

namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

structure Tight : Prop where
  matched : R.Matched
  once : R.Once
  fails : R.Fails
  size : Fintype.card I = 2 ^ Fintype.card J

variable [Nonempty J] {R}

theorem Tight.unit (t : R.Tight) (x : Point X) :
    R.err x = 0 ∨ R.err x = 1 ∨ R.err x = -1 :=
  (R.saturation t.matched t.once t.size).1 x

theorem Tight.signed (t : R.Tight) (x : Point X) (h : R.err x ≠ 0) (i : I) :
    R.sign i x = realError R.err x :=
  (R.saturation t.matched t.once t.size).2 x h i

theorem Tight.reverse (t : R.Tight) (x : Point X) (nz : R.err x ≠ 0) (j : J) :
    ∃ b, R.err (update x j b) = -R.err x := by
  have e := R.centered t.matched t.once j x
  have u (a : X j) : realError R.err (update x j a) = 0 ∨
      realError R.err (update x j a) = 1 ∨ realError R.err (update x j a) = -1 := by
    unfold realError
    exact_mod_cast t.unit (update x j a)
  obtain ⟨b,hb⟩ := opposite (R.fresh j) _ e u (x j) (by
    rw [update_eq_self]; exact Int.cast_ne_zero.mpr nz)
  rw [update_eq_self] at hb
  unfold realError at hb
  exact ⟨b, by exact_mod_cast hb⟩

theorem Tight.double (t : R.Tight) : ∃ x, R.err x = 1 := by
  obtain ⟨x,hx⟩ := R.nonzero t.fails
  rcases t.unit x with h|h|h
  · exact (hx h).elim
  · exact ⟨x,h⟩
  · obtain ⟨b,hb⟩ := t.reverse x hx (Classical.arbitrary J)
    rw [h, neg_neg] at hb
    exact ⟨_, hb⟩

theorem Tight.flip (t : R.Tight) (x : Point X) (nz : R.err x ≠ 0) (j : J) :
    ∃ b, R.err (update x j b) = -R.err x ∧ R.S j b = (R.S j (x j))ᶜ := by
  obtain ⟨b,hb⟩ := t.reverse x nz j
  refine ⟨b,hb,?_⟩
  ext i
  rw [mem_compl]
  have hn : R.sign i x ≠ 0 := by
    rw [t.signed x nz]; exact Int.cast_ne_zero.mpr nz
  have a : R.sign i (update x j b) = - R.sign i x := by
    rw [t.signed x nz, t.signed _ (by rw [hb]; exact neg_ne_zero.mpr nz)]
    simp [realError,hb]
  let g := contrast (fun _ => 1) (R.H i)
  change tensor g x ≠ 0 at hn
  rw [tensor_split g j] at hn
  change tensor g (update x j b) = - tensor g x at a
  rw [tensor_split g j, tensor_split g j x, update_self, rest_omits g j x b, ← neg_mul] at a
  have q := mul_right_cancel₀ (right_ne_zero_of_mul hn) a
  by_cases hi : i ∈ R.S j (x j) <;> by_cases hu : i ∈ R.S j b <;>
    norm_num [g, contrast, H, bit, hi, hu] at q <;> simp [hi, hu]

end Replacement
end CubeTest
