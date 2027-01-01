/-
SPDX-License-Identifier: Apache-2.0
The scalar obstruction in Empirical §5. No enumeration of orders.
Developed with OpenAI Codex.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace OrderRigidity
open Finset
noncomputable section

/-- A real in the image of the rational numbers. -/
def Q (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace Q
variable {x y : ℝ}

theorem nat (n : ℕ) : Q n := ⟨n, by simp⟩
theorem zero : Q 0 := ⟨0, by simp⟩
theorem one : Q 1 := ⟨1, by simp⟩
theorem two : Q 2 := ⟨2, by norm_num⟩
theorem three : Q 3 := ⟨3, by norm_num⟩

theorem add (a : Q x) (b : Q y) : Q (x+y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u+v, Rat.cast_add _ _⟩

theorem sub (a : Q x) (b : Q y) : Q (x-y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u-v, Rat.cast_sub _ _⟩

theorem mul (a : Q x) (b : Q y) : Q (x*y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u*v, Rat.cast_mul _ _⟩

theorem div (a : Q x) (b : Q y) : Q (x/y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u/v, Rat.cast_div _ _⟩

theorem sum {I : Type*} {s : Finset I} {f : I → ℝ}
    (h : ∀ i ∈ s, Q (f i)) : Q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem cancel {a b : ℝ} (hb : Q b) (ne : b ≠ 0) (h : Q (a*b)) : Q a := by
  have z := h.div hb
  rwa [mul_div_cancel_right₀ _ ne] at z

theorem zero_of_product {a b : ℝ} (ha : ¬Q a) (hb : Q b) (h : Q (a*b)) : b = 0 := by
  by_contra ne
  exact ha (cancel hb ne h)

end Q

/-- No ordering assumptions are needed for this rationality argument. -/
structure Profile where
  top : ℝ
  mid : ℝ
  bot : ℝ
  total : top + mid + bot = 1
  budgetQ : Q (mid + 2 * bot)
  separated : top ≠ bot
  gap : ¬Q (mid - bot)

namespace Profile
variable (w : Profile)
def budget : ℝ := w.mid + 2*w.bot
def entropy : ℝ := -(w.top * Real.log w.top + w.mid * Real.log w.mid + w.bot * Real.log w.bot)

theorem outer : w.top - w.bot = 1 - w.budget := by unfold budget; linarith only [w.total]
theorem outerQ : Q (w.top-w.bot) := by rw [w.outer]; exact Q.one.sub w.budgetQ
theorem botIrr : ¬Q w.bot := by
  intro h
  apply w.gap
  have eq : w.mid-w.bot = w.mid+2*w.bot - 3*w.bot := by ring
  rw [eq]
  exact w.budgetQ.sub (Q.three.mul h)

theorem topIrr : ¬Q w.top := by
  intro h
  exact w.botIrr (by simpa only [sub_sub_cancel] using h.sub w.outerQ)

theorem midIrr : ¬Q w.mid := by
  intro h
  apply w.botIrr
  have eq : w.bot = (w.mid+2*w.bot-w.mid)/2 := by ring
  rw [eq]
  exact (w.budgetQ.sub h).div Q.two

/-- The bottom two slots allow subtraction of a known rational amount. -/
theorem lose_signal {r t : ℝ} (rr : Q r)
    (hit : Q (w.bot * r + (w.mid-w.bot)*t)) :
    Q ((w.mid - w.bot) * (t - r/3)) := by
  have e : (w.mid-w.bot)*(t-r/3) =
      w.bot*r + (w.mid-w.bot)*t - (w.mid+2*w.bot)*r/3 := by ring
  rw [e]
  exact hit.sub ((w.budgetQ.mul rr).div Q.three)

theorem win_signal {r t : ℝ} (rr : Q r)
    (hit : Q (w.top * r + (w.mid-w.top)*t)) :
    Q ((w.mid-w.top) * (t-r/3)) := by
  have e : (w.mid-w.top)*(t-r/3) =
      w.top*r + (w.mid-w.top)*t - (2-(w.mid+2*w.bot))*r/3 := by
    linear_combination -(2*r/3) * w.total
  rw [e]
  exact hit.sub (((Q.two.sub w.budgetQ).mul rr).div Q.three)

/-- Three insertions of c in ab must conserve the ab marginal. -/
theorem insertion {x y z r u v : ℝ} (qr : Q r) (part : x+y+z=r) (flip : u+v=1)
    (qx : Q ((w.mid-w.bot)*(x-r/3)))
    (qy : Q ((w.mid-w.bot)*(y-u/3)))
    (qz : Q ((w.mid-w.bot)*(z-v/3))) : r=1/2 := by
  have h := (qx.add qy).add qz
  have e : (w.mid-w.bot)*(x-r/3) + (w.mid-w.bot)*(y-u/3) + (w.mid-w.bot)*(z-v/3)
      = (w.mid-w.bot)*((2*r-1)/3) := by
    linear_combination (w.mid-w.bot) * part - ((w.mid-w.bot)/3) * flip
  rw [e] at h
  have zero := Q.zero_of_product w.gap (((Q.two.mul qr).sub Q.one).div Q.three) h
  linarith only [zero]

/-- No assumption that t itself is rational is made here. -/
theorem pin {t : ℝ} (lo : Q ((w.mid-w.bot)*t)) (hi : Q ((w.mid-w.top)*t)) :
    t=0 := by
  have h := lo.sub hi
  rw [← sub_mul, sub_sub_sub_cancel_left] at h
  have qt : Q t := by
    apply Q.cancel w.outerQ (sub_ne_zero.mpr w.separated)
    rwa [mul_comm]
  exact Q.zero_of_product w.gap qt lo
end Profile

end
end OrderRigidity
