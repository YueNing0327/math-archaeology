/-
SPDX-License-Identifier: Apache-2.0
A constructive quadratic phase, with no search over integer or residue classes.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace RadiusPhase

def seedHeight (β : ℝ) : ℕ := ⌊9*β⌋₊ + 1
def seedIndex (β : ℝ) : ℕ := seedHeight β + 2

def gap (β : ℝ) (j d : ℕ) : ℝ := (d : ℝ) - β * (j:ℝ)^2
def phase (β : ℝ) : ℝ := gap β (seedIndex β) (seedHeight β)

/-- A uniform bound, and a sharp affine bound of slope -10. -/
def envelope (β : ℝ) : ℝ := min (2/9) (4/3-10*β)

lemma height_pos (β : ℝ) : 0 < seedHeight β := Nat.succ_pos _
lemma index_pos (β : ℝ) : 0 < seedIndex β := Nat.succ_pos _

/-- The floor is an idempotent on this interval. This follows from integrality
    and order, without separating the possible values. -/
theorem floor_idempotent {β : ℝ} (l : 1/10 < β) (h : β < 1/8) :
    let u : ℝ := ⌊9*β⌋₊
    0 ≤ u ∧ u ≤ 1 ∧ u*u = u ∧ u ≤ 9*β ∧ 9*β < u+1 := by
  have n : 0 ≤ 9*β := by linarith
  have k : ⌊9*β⌋₊ < 2 := (Nat.floor_lt n).mpr (by push_cast; linarith)
  have u : (⌊9*β⌋₊ : ℝ) ≤ 1 := Nat.cast_le_one.mpr (by omega)
  have v : (0 : ℝ) ≤ ⌊9*β⌋₊ := Nat.cast_nonneg _
  have z : (⌊9*β⌋₊ : ℝ) ≤ (⌊9*β⌋₊ : ℝ) * ⌊9*β⌋₊ := by
    exact_mod_cast Nat.le_mul_self ⌊9*β⌋₊
  exact ⟨v,u,(mul_le_of_le_one_right v u).antisymm z,Nat.floor_le n,Nat.lt_floor_add_one _⟩

/-- The positivity uses the strict upper floor inequality and the open
    endpoint β < 1/8. Both majorants use the weak lower floor inequality. -/
theorem polynomial_estimate {β u : ℝ} (l : 1/10 < β) (h : β < 1/8)
    (a : 0 ≤ u) (b : u ≤ 1) (sq : u*u = u)
    (lo : u ≤ 9*β) (hi : 9*β < u+1) :
    0 < u+1 - β*(u+3)^2 ∧ u+1 - β*(u+3)^2 ≤ envelope β := by
  have p := sub_nonneg.mpr b
  have e := congrArg (fun x : ℝ => β*x) sq
  constructor
  · let t := min (u+1-9*β) (2-16*β)
    have ht : 0 < t := lt_min (sub_pos.mpr hi) (by linarith)
    have first := mul_le_mul_of_nonneg_left (min_le_left (u+1-9*β) (2-16*β)) p
    have last := mul_le_mul_of_nonneg_left (min_le_right (u+1-9*β) (2-16*β)) a
    unfold t at ht
    linarith only [ht,first,last,sq,e]
  · apply le_min
    · have s := mul_nonneg p (show 0 ≤ 9*β-7/9 by linarith)
      have t := mul_nonneg a (show 0 ≤ 16*β-(16/9)*u by linarith)
      linarith only [s,t,sq,e]
    · have s := mul_nonneg p (show 0 ≤ 1/3-β by linarith)
      have t := mul_nonneg a (show 0 ≤ 6*β-(2/3)*u by linarith)
      linarith only [s,t,sq,e]

theorem phase_bounds {β : ℝ} (l : 1/10 < β) (h : β < 1/8) :
    0 < phase β ∧ phase β ≤ envelope β := by
  obtain ⟨a,b,sq,lo,hi⟩ := floor_idempotent l h
  have e : phase β = (⌊9*β⌋₊:ℝ)+1 - β*((⌊9*β⌋₊:ℝ)+3)^2 := by
    unfold phase gap seedIndex seedHeight
    push_cast
    ring
  rw [e]
  exact polynomial_estimate l h a b sq lo hi

theorem below_original (β : ℝ) : envelope β < 11/8-10*β :=
  (min_le_right _ _).trans_lt (by linarith)

theorem seed_window {β L : ℝ} (l : 1/10 < β) (h : β < 1/8)
    (above : envelope β < L) : 0 < phase β ∧ phase β < L :=
  ⟨(phase_bounds l h).1,(phase_bounds l h).2.trans_lt above⟩

/-- The requested window, with the actual positive integers exposed. -/
theorem explicit_witness {β L : ℝ} (l : 1/10 < β) (h : β < 1/8)
    (above : 11/8-10*β < L) :
    ∃ j d : ℕ, 0 < j ∧ 0 < d ∧ d = ⌊9*β⌋₊ + 1 ∧ j = d+2 ∧
      0 < (d:ℝ) - β*(j:ℝ)^2 ∧ (d:ℝ) - β*(j:ℝ)^2 < L :=
  ⟨seedIndex β,seedHeight β,index_pos β,height_pos β,rfl,rfl,
    seed_window l h ((below_original _).trans above)⟩

end RadiusPhase
