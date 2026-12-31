/-
SPDX-License-Identifier: Apache-2.0
Condition on an arbitrary prefix label, including unused values of that label.
Every row index remains distinct when two rows of the table are equal.
-/
import PairCurve

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A B C I : Type*} [Fintype U]
variable (p : U → B)

abbrev Fiber (b : B) := {x // p x = b}

def restrict (g : U → C) (b : B) (x : Fiber p b) : C := g x.val

theorem mass_fiber (g : U → C) (b : B) (x : Fiber p b) :
    mass (restrict p g b) x = mass (joint p g) x.val := by
  have e : (block (restrict p g b) x).image Subtype.val = block (joint p g) x.val := by
    ext u
    rw [mem_image,mem_block]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact Prod.ext (v.property.trans x.property.symm)
        ((mem_block (restrict p g b) x v).mp hv)
    · intro e
      let v : Fiber p b := ⟨u,(congrArg Prod.fst e).trans x.property⟩
      exact ⟨v,(mem_block _ _ _).mpr (congrArg Prod.snd e),rfl⟩
  unfold mass
  rw [← e,card_image_of_injective _ Subtype.val_injective]

variable [Fintype B]

theorem count_fibers : ∑ b, count (Fiber p b) = count U := by
  simpa [count,Fiber] using Fintype.sum_fiberwise p (fun _ => (1:ℝ))

theorem occupied_fibers (g : U → C) :
    ∑ b, occupied (restrict p g b) = occupied (joint p g) := by
  simp only [← reciprocal_sum,mass_fiber]
  exact Fintype.sum_fiberwise p (fun u => (mass (joint p g) u)⁻¹)

theorem deficit_fibers (g : U → C) :
    ∑ b, deficit (restrict p g b) = deficit (joint p g) := by
  unfold deficit
  rw [sum_sub_distrib,count_fibers,occupied_fibers]

variable [Fintype I] (T : I → U → A)

/-- Sum (not average) of the deficits after fixing the prefix and extending by
    two ordered distinct columns. -/
def extensions : ℝ := off (fun i j => deficit (joint p (joint (T i) (T j))))

theorem extension_sum :
    ∑ b, pairTotal (fun i => restrict p (T i) b) = extensions p T := by
  unfold pairTotal off
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e]
  · simp only [e,ite_false]
    exact deficit_fibers p (joint (T i) (T j))

/-- Evaluation of the curve at the average fiber size lower-bounds the average
    error after extending an arbitrary prefix by two columns. -/
theorem prefix_bound [Fintype A] (hs : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A)
    (nb : 0 < count B) :
    count B * curve (count A) (count I) (count U / count B) * (count I * (count I - 1))
      ≤ extensions p T := by
  have s : 1 < count I := Nat.one_lt_cast.mpr hs
  have r : 1 < count A := Nat.one_lt_cast.mpr hr
  have h := sum_curve (fun b => count (Fiber p b)) r s nb
  rw [count_fibers] at h
  have z := h.trans (sum_le_sum (s:=univ) fun b _ =>
    all_rows (fun i => restrict p (T i) b) hs hr)
  unfold meanDefect at z
  simp only [div_eq_mul_inv _ (count I * (count I - 1)),← sum_mul] at z
  rw [extension_sum,← div_eq_mul_inv] at z
  exact (le_div_iff₀ (mul_pos (zero_lt_one.trans s) (sub_pos.mpr s))).mp z

end PairDefect
