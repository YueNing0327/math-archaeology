/-
SPDX-License-Identifier: Apache-2.0
Derive the rationality obstruction and geometric score law from the
symbolic non-square discriminant. Developed with OpenAI Codex.
-/
import OrderScalars

namespace OrderRigidity
noncomputable section
open Finset

structure Geometric (w : Profile) : Prop where
  top : 0 < w.top
  mid : 0 < w.mid
  bot : 0 < w.bot
  geometric : w.top * w.bot = w.mid^2

namespace Geometric
variable {w : Profile} (g : Geometric w)
include g

theorem bend : 0 < w.top + w.bot - 2*w.mid := by
  have positive := sq_pos_of_ne_zero (sub_ne_zero.mpr w.separated)
  have e : (w.top + w.bot - 2*w.mid)*(w.top + w.bot + 2*w.mid) = (w.top-w.bot)^2 := by
    linear_combination 4 * g.geometric
  by_contra! h
  have nn : 0 ≤ w.top + w.bot + 2*w.mid := by linarith only [g.top,g.mid,g.bot]
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h nn)) (e.symm ▸ positive)

theorem log_relation : Real.log w.top + Real.log w.bot = 2 * Real.log w.mid := by
  rw [← Real.log_mul g.top.ne' g.bot.ne', g.geometric,Real.log_pow]
  norm_num

theorem entropy_affine : w.entropy =
    -(Real.log w.top + w.budget*(Real.log w.mid-Real.log w.top)) := by
  unfold Profile.entropy Profile.budget
  linear_combination -(Real.log w.top) * w.total - w.bot * g.log_relation

end Geometric

def disc (m : ℝ) := 1 + 6*m - 3*m^2
def bottom (m : ℝ) := (1 + 3*m - Real.sqrt (disc m)) / 6

/-- This version is quantified over real m with an explicit rational witness.
Non-square means there is no rational square root (of either sign). -/
structure Budget (m : ℝ) : Prop where
  pos : 0 < m
  lt_one : m < 1
  rational : Q m
  nonsquare : ¬ ∃ z : ℚ, (z:ℝ)^2 = disc m

namespace Budget
variable {m : ℝ} (h : Budget m)

include h
theorem disc_gt : 1 < disc m := by
  unfold disc
  nlinarith only [h.pos, mul_pos h.pos (sub_pos.mpr h.lt_one)]

theorem sq : Real.sqrt (disc m) ^ 2 = disc m :=
  Real.sq_sqrt (zero_le_one.trans h.disc_gt.le)

theorem bot_pos : 0 < bottom m := by
  have n : 0 < 1+3*m := by linarith only [h.pos]
  have less : Real.sqrt (disc m) ^ 2 < (1+3*m)^2 := by
    rw [h.sq]
    unfold disc
    nlinarith only [sq_pos_of_ne_zero h.pos.ne']
  unfold bottom
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  by_contra! bad
  exact (not_le_of_gt less) (pow_le_pow_left₀ n.le bad 2)

theorem mid_pos : 0 < m - 2 * bottom m := by
  have hi := h.disc_gt
  have sq := h.sq
  have hp := Real.sqrt_nonneg (disc m)
  unfold bottom
  by_contra! bad
  nlinarith only [hi,sq,hp,bad]

theorem gap_irr : ¬ Q ((m-2*bottom m)-bottom m) := by
  intro bad
  have eq : Real.sqrt (disc m) = 2*((m-2*bottom m)-bottom m) + (1+m) := by
    unfold bottom; ring
  have q : Q (Real.sqrt (disc m)) := by
    rw [eq]
    exact (Q.two.mul bad).add (Q.one.add h.rational)
  obtain ⟨z,hz⟩ := q
  exact h.nonsquare ⟨z,by rw [hz,h.sq]⟩

def profile : Profile where
  top := 1-m+bottom m
  mid := m-2*bottom m
  bot := bottom m
  total := by ring
  budgetQ := by ring_nf; exact h.rational
  separated := by linarith only [h.lt_one]
  gap := h.gap_irr

theorem budget_eq : h.profile.budget = m := by
  unfold Profile.budget profile
  dsimp
  ring

theorem geometry : Geometric h.profile := by
  refine ⟨?_,h.mid_pos,h.bot_pos,?_⟩
  · change 0 < 1-m+bottom m
    exact add_pos (sub_pos.mpr h.lt_one) h.bot_pos
  · change (1-m+bottom m)*bottom m=(m-2*bottom m)^2
    have sq := h.sq
    unfold disc at sq
    unfold bottom disc
    linear_combination -(1:ℝ)/12 * sq

end Budget
end
end OrderRigidity
