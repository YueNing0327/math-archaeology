/-
SPDX-License-Identifier: Apache-2.0
The optimal completion of the blank/revealing example leaves exactly the
uncertainty of a single binary flag. No strict positivity of the flag is needed.
-/
import Blank

open Finset
noncomputable section
namespace Peel

def h2 (x : ℝ) : ℝ := -(x * Real.log x + (1-x) * Real.log (1-x))

namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

theorem residual_entropy :
    divg B.rho B.nu = (∑ j, ent (B.axis j)) - ent B.rho := by
  have h (c : Cells X) : Real.log (B.nu c) = ∑ j, Real.log (B.axis j (c j)) :=
    Real.log_prod (f := fun j => B.axis j (c j)) (fun j _ => (B.live j _).ne')
  have cross : (∑ c, B.rho c * Real.log (B.nu c)) = -∑ j, ent (B.axis j) := by
    simp only [h,mul_sum,ent,sum_neg_distrib,neg_neg]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => B.rho_axes j (fun a => Real.log (B.axis j a))
  simp only [divg,term,mul_sub,sum_sub_distrib]
  rw [cross]
  simp only [ent]
  ring

variable [∀ j, DecidableEq (X j)]

def flag : Table (Option (Cells X)) X
  | none, _ => B.eps
  | some x, c => if x = c then 1-B.eps else 0

theorem flag_exact (i : Option (Cells X)) (c : Cells X) :
    B.blank.star i c = B.rho c * B.flag i c := by
  cases i with
  | none =>
    rw [star,keep,B.blank_none,B.blank_peel,B.blank_nu,B.blank_rho,flag]
    ring
  | some x =>
    simp only [star,keep,B.reveal_peel,B.blank_some,zero_mul,sub_zero,add_zero,flag]
    split <;> ring

theorem flag_cost :
    -(∑ i, ∑ c, B.blank.star i c * Real.log (B.flag i c)) = h2 B.eps := by
  have f (x : Cells X) : (∑ c, B.blank.star (some x) c * Real.log (B.flag (some x) c)) =
      B.rho x * ((1-B.eps) * Real.log (1-B.eps)) := by
    rw [sum_eq_single x]
    · rw [B.flag_exact,flag,ite_eq_left rfl,mul_assoc]
    · intro c _ ne
      simp [flag,ne.symm]
    · simp
  rw [Fintype.sum_option]
  simp only [f]
  simp only [B.flag_exact,flag,← sum_mul,B.rho_total,one_mul,h2]

theorem blank_binary : B.blank.M = h2 B.eps := by
  have m := B.blank.equality_forces
    (B.blank.equality_of_tests B.blank_flat B.blank_additive)
  rw [← m.2,B.blank.star_fits.score_exact B.flag, B.flag_cost]
  rw [B.blank.star_column,B.blank_rho]
  exact B.flag_exact

theorem blank_eta :
    B.blank.eta = h2 B.eps + (1-B.eps) * (ent B.rho - ∑ j, ent (B.axis j)) := by
  have h := B.sharp.2.2.2
  rw [B.blank_binary,B.residual_entropy] at h
  linarith only [h]

end Model
end Peel
