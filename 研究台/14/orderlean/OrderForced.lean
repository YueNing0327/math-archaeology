/-
SPDX-License-Identifier: Apache-2.0
Every comparison on a positive cell is forced by the actual posterior.
No tie is possible on a selected positive field value.
Developed with OpenAI Codex.
-/
import OrderLaw

namespace OrderRigidity
noncomputable section
open Finset
open scoped Classical

namespace Geometric
variable {w : Profile} (g : Geometric w)
include g

theorem descending (dir : w.budget < 1) :
    w.bot < w.mid ∧ w.mid < w.top := by
  have diff : w.bot < w.top := by linarith only [w.outer,dir]
  constructor
  · by_contra! nogap
    have b := mul_le_mul nogap nogap g.mid.le g.bot.le
    linarith only [b,g.geometric,mul_lt_mul_of_pos_right diff g.bot]
  · by_contra! nogap
    have b := mul_le_mul nogap nogap g.top.le g.mid.le
    linarith only [b,g.geometric,mul_lt_mul_of_pos_left diff g.top]

end Geometric

variable {Ω Ω' L I V : Type*} [Fintype Ω] [Fintype Ω'] [Fintype L]

namespace Achiever
variable {A : Table Ω L} {w : Profile} (h : Achiever A w)
include h

theorem strict (g : Geometric w) (dir : w.budget < 1)
    {i : Ω} {a b : L} (ab : A.beats i a b) : A.post i b < A.post i a := by
  have lt := (h.ranked g).strict_loss i ab
  have inc : (A.loss i a : ℝ) < A.loss i b := by exact_mod_cast lt
  have dec := sub_neg.mpr (Real.log_lt_log g.mid (g.descending dir).2)
  rw [h.match_cells g,h.match_cells g]
  apply (Real.log_lt_log_iff (A.pos_ref w g i b) (A.pos_ref w g i a)).mp
  unfold Table.refMass
  rw [(w.rate_info g (A.loss_bound i b)).2,(w.rate_info g (A.loss_bound i a)).2]
  exact add_lt_add_right (mul_lt_mul_of_neg_right inc dec) _

theorem forced (g : Geometric w) (dir : w.budget < 1) (i : Ω) (a b : L) :
    A.beats i a b ↔ A.post i b < A.post i a := by
  refine ⟨h.strict g dir,?_⟩
  intro lt
  have ne : a ≠ b := fun e => (ne_of_lt lt) (congrArg (A.post i) e.symm)
  exact (A.flip _ _ _ ne).mpr (fun ba => (not_lt_of_ge lt.le) (h.strict g dir ba))

/-- Two optimal schedules on the same gridded posterior yield the
same directions, not only the same distribution of directions. -/
theorem pointwise {B : Table Ω L} (k : Achiever B w) (g : Geometric w)
    (dir : w.budget < 1) (same : A.post = B.post) : A.beats = B.beats := by
  funext i a b
  apply propext
  rw [h.forced g dir,k.forced g dir,same]

theorem no_ties (g : Geometric w) (dir : w.budget < 1)
    {z : Ω → V} {a b : L} (read : Reads z (A.edge a b)) {i : Ω} (win : A.beats i a b) :
    A.panel z (z i) b < A.panel z (z i) a := by
  unfold Table.panel Table.joint
  apply sum_lt_sum
  · intro j _
    by_cases eq : z j = z i
    · rw [ite_eq_left eq,ite_eq_left eq]
      exact (mul_lt_mul_of_pos_left (h.strict g dir ((read i j eq.symm).mp win)) (A.pos j)).le
    rw [ite_eq_right eq,ite_eq_right eq]
  · refine ⟨i,mem_univ _,?_⟩
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact mul_lt_mul_of_pos_left (h.strict g dir win) (A.pos i)

/-- The full posterior already takes its smaller cost in every binary match. -/
theorem pair_min (g : Geometric w) (dir : w.budget < 1) {a b : L} (ne : a ≠ b) :
    A.pairCost a b = ∑ i, min (A.mass i * A.post i a) (A.mass i * A.post i b) := by
  unfold Table.pairCost Table.joint Table.edge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ab : A.beats i a b
  · have lt := mul_lt_mul_of_pos_left (h.strict g dir ab) (A.pos i)
    rw [ite_eq_left ab,ite_eq_right ((A.flip i _ _ ne).mp ab),add_zero,min_eq_right lt.le]
  · have ba := (A.flip i _ _ ne.symm).mpr ab
    have lt := mul_lt_mul_of_pos_left (h.strict g dir ba) (A.pos i)
    rw [ite_eq_right ab,ite_eq_left ba,zero_add,min_eq_left lt.le]

/-- Hence no single field, even an additional one, can improve this error. -/
theorem best_possible [Fintype V] (g : Geometric w) (dir : w.budget < 1)
    (z : Ω → V) {a b : L} (ne : a ≠ b) :
    A.pairCost a b ≤ A.duel z a b := by
  rw [h.pair_min g dir ne,Table.duel]
  let c := fun i => min (A.mass i * A.post i a) (A.mass i * A.post i b)
  rw [← sum_fiberwise_of_maps_to (t:=univ) (g:=z) (fun _ _ => mem_univ _) c]
  apply sum_le_sum
  intro v _
  unfold Table.panel Table.joint
  rw [sum_filter]
  apply le_min
  · apply sum_le_sum
    intro i _
    by_cases e : z i = v
    · rw [ite_eq_left e,ite_eq_left e]
      exact min_le_left _ _
    rw [ite_eq_right e,ite_eq_right e]
  · apply sum_le_sum
    intro i _
    by_cases e : z i = v
    · rw [ite_eq_left e,ite_eq_left e]
      exact min_le_right _ _
    rw [ite_eq_right e,ite_eq_right e]

theorem optimal {Fields : I → Type*} [∀ j, Fintype (Fields j)]
    (D : Reports A I Fields) (g : Geometric w) (dir : w.budget < 1) : D.Optimal := by
  have vote (a b : L) (ne : a ≠ b) : A.bestOn (D.read (D.byAxis a b)) a b := by
    intro i
    have r := D.localRule a b ne
    have rev : Reads (D.read (D.byAxis a b)) (A.edge b a) := by
      intro j k e
      unfold Table.edge
      rw [A.flip j _ _ ne.symm,A.flip k _ _ ne.symm]
      exact not_congr (r j k e)
    exact ⟨fun ab => (h.no_ties g dir r ab).le,fun ba => (h.no_ties g dir rev ba).le⟩
  refine ⟨vote,?_⟩
  intro a b ne j
  rw [← A.cost_duel ne (D.localRule a b ne) (vote a b ne)]
  exact h.best_possible g dir _ ne

end Achiever
end
end OrderRigidity
