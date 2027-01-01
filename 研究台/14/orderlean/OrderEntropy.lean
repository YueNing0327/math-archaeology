/-
SPDX-License-Identifier: Apache-2.0
From equality in the entropy budget to actual row posteriors. No independence
assumption on the data fields. Developed with OpenAI Codex.
-/
import OrderTournament

namespace OrderRigidity
noncomputable section
open Finset

def divergence (p q : ℝ) : ℝ := p * Real.log p - p * Real.log q - p + q

theorem strict_tangent {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (ne : p ≠ q) :
    0 < divergence p q := by
  unfold divergence
  rcases eq_or_lt_of_le hp with e|p0
  · subst p
    simpa using hq
  have excl : q/p ≠ 1 := by
    intro eq
    exact ne (by simpa using ((div_eq_iff p0.ne').mp eq).symm)
  have l := Real.log_lt_sub_one_of_pos (div_pos hq p0) excl
  rw [Real.log_div hq.ne' p0.ne'] at l
  have z := mul_lt_mul_of_pos_right l p0
  rw [sub_mul,sub_mul, div_mul_cancel₀ _ p0.ne'] at z
  linarith only [z]

theorem tangent {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ divergence p q := by
  by_cases e : p = q
  · subst p; unfold divergence; exact le_of_eq (by ring)
  exact (strict_tangent hp hq e).le

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

namespace Table
variable (A : Table Ω L)

def meanLoss (i : Ω) : ℝ := ∑ a, A.post i a * A.loss i a
def expected : ℝ := ∑ i, A.mass i * A.meanLoss i

def negEntropy (i : Ω) : ℝ := ∑ a, A.post i a * Real.log (A.post i a)
def conditionalEntropy : ℝ := -(∑ i, A.mass i * A.negEntropy i)

variable (w : Profile)

/-- Slack from unused probability plus a sum of strictly convex remainders. -/
def rowGap (i : Ω) :=
  (1 - ∑ a, A.refMass w i a) + ∑ a, divergence (A.post i a) (A.refMass w i a)

theorem pos_ref (g : Geometric w) (i : Ω) (a : L) : 0 < A.refMass w i a :=
  (w.rate_info g (A.loss_bound i a)).1

theorem row_nonneg (g : Geometric w) (i : Ω) : 0 ≤ A.rowGap w i := by
  exact add_nonneg (sub_nonneg.mpr (A.ref_le w g i))
    (sum_nonneg fun a _ => tangent (A.nn i a) (A.pos_ref w g i a))

theorem row_match (g : Geometric w) (i : Ω) (z : A.rowGap w i = 0) :
    ∀ a, A.post i a = A.refMass w i a := by
  intro a
  by_contra ne
  have gap := strict_tangent (A.nn i a) (A.pos_ref w g i a) ne
  have nn (a : L) (_ : a ∈ univ) : 0 ≤ divergence (A.post i a) (A.refMass w i a) :=
    tangent (A.nn i a) (A.pos_ref w g i a)
  have lo := single_le_sum nn (mem_univ a)
  have h : 0 < A.rowGap w i := add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr (A.ref_le w g i)) (gap.trans_le lo)
  exact (ne_of_gt h) z

theorem mean_log (g : Geometric w) (i : Ω) :
    (∑ a, A.post i a * Real.log (A.refMass w i a)) =
      Real.log w.top + A.meanLoss i * (Real.log w.mid - Real.log w.top) := by
  let m := Real.log w.mid - Real.log w.top
  calc
    _ = ∑ a, (A.post i a * Real.log w.top + A.post i a * A.loss i a * m) := by
      refine sum_congr rfl ?_
      intro a _
      rw [refMass,(w.rate_info g (A.loss_bound i a)).2,mul_add,mul_assoc]
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,A.norm,one_mul]; rfl

theorem gap_id (g : Geometric w) (i : Ω) :
    A.rowGap w i =
      A.negEntropy i - (Real.log w.top + A.meanLoss i * (Real.log w.mid - Real.log w.top)) := by
  unfold rowGap divergence negEntropy
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,A.norm,A.mean_log w g]
  ring

theorem decomposition (g : Geometric w) (cost : A.expected = w.budget) :
    w.entropy - A.conditionalEntropy = ∑ i, A.mass i * A.rowGap w i := by
  let t := Real.log w.mid - Real.log w.top
  have e : (∑ i, A.mass i * A.rowGap w i) =
      ∑ i, (A.mass i * A.negEntropy i -
          (A.mass i * Real.log w.top + A.mass i * A.meanLoss i * t)) := by
    refine sum_congr rfl ?_
    intro i _
    rw [A.gap_id w g,mul_sub,mul_add,mul_assoc]
  unfold expected at cost
  rw [e,sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,A.total,one_mul,cost,
      g.entropy_affine,conditionalEntropy]
  unfold t
  ring

theorem upper (g : Geometric w) (cost : A.expected = w.budget) :
    A.conditionalEntropy ≤ w.entropy := by
  apply sub_nonneg.mp
  rw [A.decomposition w g cost]
  exact sum_nonneg fun i _ => mul_nonneg (A.pos i).le (A.row_nonneg w g i)

end Table

/-- This is an equality hypothesis on an arbitrary real joint law, not
an assumption on its order masses, on its posteriors or on transitivity. -/
structure Achiever (A : Table Ω L) (w : Profile) : Prop where
  cost : A.expected = w.budget
  equality : A.conditionalEntropy = w.entropy

namespace Achiever
variable {A : Table Ω L} {w : Profile} (h : Achiever A w)
include h

theorem match_cells (g : Geometric w) :
    ∀ i a, A.post i a = A.refMass w i a := by
  have sum := (A.decomposition w g h.cost).symm
  rw [h.equality,sub_self] at sum
  have nn (i : Ω) (_ : i ∈ univ) : 0 ≤ A.mass i * A.rowGap w i :=
    mul_nonneg (A.pos i).le (A.row_nonneg w g i)
  intro i
  have z := (sum_eq_zero_iff_of_nonneg nn).mp sum i (mem_univ i)
  exact A.row_match w g i ((mul_eq_zero.mp z).resolve_left (A.pos i).ne')

theorem ranked (g : Geometric w) : Ranked A w :=
  A.ranked_of_match w g (h.match_cells g)

end Achiever
end
end OrderRigidity
