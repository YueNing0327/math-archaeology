/-
SPDX-License-Identifier: Apache-2.0
The piecewise defect curve and a supporting line at every reference row count.
-/
import PairSquare

noncomputable section
namespace PairDefect
open Finset
open scoped Classical


/-- Untruncated quadratic-over-linear expression. -/
def raw (r s x : ℝ) : ℝ := (s*(x-r)^2/(r*(x-1))-(x-r))/(s-1)

/-- Zero below the alphabet size; the clipped lower bound above it. -/
def curve (r s x : ℝ) : ℝ := if x ≤ r then 0 else max 0 (raw r s x)

lemma curve_nonneg (r s x : ℝ) : 0 ≤ curve r s x := by
  unfold curve
  split
  · exact le_rfl
  · exact le_max_left _ _

lemma curve_active {r s x : ℝ} (hs : 1 < s) (hx : r < x) :
    curve r s x = max 0 (s*(x-r)^2/(r*(x-1))-(x-r))/(s-1) := by
  have p := sub_pos.mpr hs
  rw [curve,ite_eq_right (not_le.mpr hx),raw,div_eq_mul_inv,
    div_eq_mul_inv (max _ _) (s-1),max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul]

lemma raw_below {r s x : ℝ} (xge : r ≤ x) : raw r s x ≤ curve r s x := by
  rcases xge.eq_or_lt with e|e
  · subst x
    simp [raw,curve]
  · rw [curve,ite_eq_right (not_le.mpr e)]
    exact le_max_right _ _

def tangent (r s y : ℝ) : ℝ := (s/r * (1 - (r-1)^2/(y-1)^2) - 1)/(s-1)

theorem raw_support {r s x y : ℝ} (hr : 1 < r) (hs : 1 < s) (hx : 1 < x) (hy : 1 < y) :
    raw r s y + tangent r s y * (x-y) ≤ raw r s x := by
  have pr := zero_lt_one.trans hr
  have ps := sub_pos.mpr hs
  have px := sub_pos.mpr hx
  have py := sub_pos.mpr hy
  have h : raw r s x - (raw r s y + tangent r s y * (x-y)) =
      s*(r-1)^2*(x-y)^2/(r*(s-1)*(x-1)*(y-1)^2) := by
    unfold raw tangent
    field_simp
    ring
  rw [← sub_nonneg,h]
  have p := zero_lt_one.trans hs
  positivity

/-- A global supporting line even when some fibers are empty. -/
theorem curve_support {r s : ℝ} (hr : 1 < r) (hs : 1 < s) (y : ℝ) :
    ∃ a : ℝ, ∀ x : ℝ, curve r s y + a * (x-y) ≤ curve r s x := by
  by_cases zero : curve r s y = 0
  · exact ⟨0,fun x => by simpa only [zero,zero_mul,add_zero] using curve_nonneg r s x⟩
  have ry : r < y := lt_of_not_ge fun h => zero (ite_eq_left h)
  have active : 0 < raw r s y := by
    by_contra! h
    exact zero (by rw [curve,ite_eq_right (not_le.mpr ry),max_eq_left h])
  have at_r := raw_support hr hs hr (hr.trans ry)
  rw [show raw r s r = 0 by simp [raw]] at at_r
  have nonneg : 0 ≤ tangent r s y := by
    by_contra! h
    linarith only [at_r,active,mul_pos_of_neg_of_neg h (sub_neg.mpr ry)]
  refine ⟨tangent r s y,fun x => ?_⟩
  rw [curve,ite_eq_right (not_le.mpr ry),max_eq_right active.le]
  rcases le_total x r with hx|hx
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hx y) nonneg)).trans (at_r.trans (curve_nonneg _ _ _))
  · exact (raw_support hr hs (hr.trans_le hx) (hr.trans ry)).trans (raw_below hx)

theorem sum_curve {B : Type*} [Fintype B] (n : B → ℝ) {r s : ℝ}
    (hr : 1 < r) (hs : 1 < s) (nb : 0 < count B) :
    count B * curve r s ((∑ b, n b) / count B) ≤ ∑ b, curve r s (n b) := by
  let y := (∑ b, n b)/count B
  obtain ⟨a,ha⟩ := curve_support hr hs y
  have h := sum_le_sum (s:=univ) fun b _ => ha (n b)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have z : (Fintype.card B : ℝ) * y = ∑ b, n b := mul_div_cancel₀ _ nb.ne'
  rw [z,sub_self,mul_zero,add_zero] at h
  exact h

variable {U I A : Type*} [Fintype U] [Fintype I] [Fintype A]

/-- No lower bound on the row count: includes empty tables. -/
theorem all_rows (T : I → U → A) (hs : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A) :
    curve (count A) (count I) (count U) ≤ meanDefect T := by
  rcases le_or_gt (Fintype.card U) (Fintype.card A) with h|h
  · rw [curve,ite_eq_left (show count U ≤ count A from Nat.cast_le.mpr h)]
    have p : 1 < count I := Nat.one_lt_cast.mpr hs
    exact div_nonneg (pairTotal_nonneg T)
      (mul_nonneg (zero_le_one.trans p.le) (sub_nonneg.mpr p.le))
  · rw [curve_active (show 1 < count I from Nat.one_lt_cast.mpr hs) (show count A < count U from Nat.cast_lt.mpr h)]
    exact pair_bound T hs hr h.le

end PairDefect
