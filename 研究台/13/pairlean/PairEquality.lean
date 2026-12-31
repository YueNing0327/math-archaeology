/-
SPDX-License-Identifier: Apache-2.0
Equality in the active range, including the threshold itself.
-/
import PairRigidity
import PairSquare

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype I]

lemma three_zero {a b c d : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) (nd : 0 ≤ d)
    (e : 0 = a + b + c + d) : a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma mean_eq_total {b s q d : ℝ} (hs : 1 < s) :
    (b / (s*(s-1)) = (s*d^2 / q - d) / (s-1)) ↔
      b = (s*d)^2 / q - s*d := by
  have p := zero_lt_one.trans hs
  have h := (sub_pos.mpr hs).ne'
  rw [← div_div,div_left_inj₀ h,div_eq_iff p.ne']
  rw [show (s*d^2/q-d)*s = (s*d)^2/q-s*d by ring]

lemma active_max {s d q : ℝ} (hs : 1 < s) (hq : 0 < q) (active : q ≤ s*d) :
    max 0 (s*d^2/q - d) = s*d^2/q - d := by
  have ps := zero_lt_one.trans hs
  have pd : 0 < d := pos_of_mul_pos_right (hq.trans_le active) ps.le
  apply max_eq_right
  rw [sub_nonneg,le_div_iff₀ hq]
  exact (mul_le_mul_of_nonneg_left active pd.le).trans_eq (by ring)

variable (T : I → U → A)

/-- If the untruncated estimate vanishes exactly, all curvature, row-pair
    variance and unsaturated intersections must vanish. -/
theorem total_equality {r : ℝ} (hr : 0 < r) (hm : 1 < count U) (small : r ≤ count U)
    (budget : Budget T r) (active : r*(count U-1) ≤ count I*(count U-r)) :
    pairTotal T = (count I*(count U-r))^2 / (r*(count U-1)) - count I*(count U-r) ↔
      Uniform T r ∧ Regular T r ∧ Unsplittable T r := by
  let t := count I*(count U-r)
  let q := r*(count U-1)
  have p := zero_lt_one.trans hm
  have n := sub_pos.mpr hm
  have qp : 0 < q := mul_pos hr n
  have e := ledger T hr hm t
  constructor
  · intro eq
    change pairTotal T = t^2 / q - t at eq
    have eq' : pairTotal T - (t^2 / (r*(count U-1)) - t) = 0 := sub_eq_zero.mpr eq
    rw [eq'] at e
    have dt : t ≤ diagonal T := budget_diagonal T budget
    have at' : q ≤ t := active
    have dp := (qp.trans_le at').trans_le dt
    have last := div_nonneg (mul_nonneg (sub_nonneg.mpr dt)
      (sub_nonneg.mpr (at'.trans (le_add_of_nonneg_left dp.le)))) qp.le
    have co := correction_nonneg T hr small budget
    have f : 0 < 2 * √(count U/r) * diagonal T + correction T r := by positivity
    have z := three_zero (collisionLoss_nonneg T) (spread_nonneg (features T))
      (div_nonneg (mul_nonneg co f.le) (mul_pos p n).le) last e
    have c0 := z.2.2
    rw [div_eq_zero_iff,mul_eq_zero] at c0
    have bal := uniform_of_correction T hr small budget
      ((c0.resolve_right (mul_pos p n).ne').resolve_right f.ne')
    exact ⟨bal,(spread_zero_iff T hr hm bal).mp z.2.1,(collision_zero_iff T bal).mp z.1⟩
  · rintro ⟨bal,reg,uns⟩
    obtain ⟨di,co⟩ := uniform_totals T hr p bal
    have d : diagonal T = t := di
    apply sub_eq_zero.mp
    have e' := e
    rw [(spread_zero_iff T hr hm bal).mpr reg,(collision_zero_iff T bal).mpr uns,
      co,d] at e'
    simpa only [sub_self,zero_mul,zero_div,zero_add] using e'

/-- Every equality condition is phrased in the original table. This characterizes
    equality also when the active lower bound is exactly zero. -/
theorem equality_iff {r : ℝ} (hs : 1 < count I) (hr : 0 < r) (hm : 1 < count U)
    (small : r ≤ count U) (budget : Budget T r)
    (active : r*(count U-1) ≤ count I*(count U-r)) :
    meanDefect T =
        max 0 (count I * (count U-r)^2 / (r*(count U-1)) - (count U-r)) / (count I-1) ↔
      Uniform T r ∧ Regular T r ∧ Unsplittable T r := by
  rw [active_max hs (mul_pos hr (sub_pos.mpr hm)) active,meanDefect,mean_eq_total hs]
  exact total_equality T hr hm small budget active

/-- The square specialization in the range s ≥ r+1. -/
theorem square_equality_iff [Fintype A] (hr : 2 ≤ Fintype.card A)
    (hm : Fintype.card U = (Fintype.card A)^2)
    (active : Fintype.card A + 1 ≤ Fintype.card I) :
    meanDefect T = count A * (count A-1) * (count I-count A-1) /
        ((count A+1)*(count I-1)) ↔
    Uniform T (count A) ∧ Regular T (count A) ∧ Unsplittable T (count A) := by
  have hs : 1 < count I := Nat.one_lt_cast.mpr (by omega)
  have p : 1 < count A := Nat.one_lt_cast.mpr hr
  have m := square_rows hm
  have small : count A ≤ count U := by rw [m]; nlinarith [sq_nonneg (count A-1)]
  have hi := p.trans_le small
  have s : count A + 1 ≤ count I := by
    unfold count
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_le]
    exact active
  have a : count A*(count U-1) ≤ count I*(count U-count A) := by
    have step := mul_le_mul_of_nonneg_right s (sub_nonneg.mpr small)
    rw [m] at step ⊢
    linarith only [step]
  have h := equality_iff T hs (zero_lt_one.trans p) hi small (alphabet_budget T) a
  rw [active_max hs (mul_pos (zero_lt_one.trans p) (sub_pos.mpr hi)) a,m,
      square_reduce p hs] at h
  exact h

end PairDefect
