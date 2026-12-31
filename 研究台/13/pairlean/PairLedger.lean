/-
SPDX-License-Identifier: Apache-2.0
An exact ledger for slack. It separates block collisions, unequal row-pair loads,
curvature / missing symbols, and the final diagonal substitution.
-/
import PairBound

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype I]

def loadMean (f : U → U → ℝ) : ℝ :=
  (∑ u, ∑ v, f u v) / (count U * (count U - 1))

def spread (f : U → U → ℝ) : ℝ :=
  off (fun u v => (f u v - loadMean f)^2)

lemma spread_nonneg (f : U → U → ℝ) : 0 ≤ spread f := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split
  · exact le_rfl
  · exact sq_nonneg _

lemma off_constant (k : ℝ) : off (fun _ _ : U => k) = count U * (count U - 1) * k := by
  rw [← off_one]
  unfold off
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  split <;> simp

theorem spread_eq (f : U → U → ℝ) (diag : ∀ u, f u u = 0) (hm : 1 < count U) :
    spread f = (∑ u, ∑ v, (f u v)^2) -
      (∑ u, ∑ v, f u v)^2 / (count U * (count U - 1)) := by
  let a := loadMean f
  have point (u v : U) :
      (if u = v then 0 else (f u v - a)^2) =
        (f u v)^2 - 2*a*f u v + (if u = v then 0 else a^2) := by
    split
    next e => subst v; simp [diag]
    next => ring
  have k := off_constant (U:=U) (a^2)
  unfold off at k
  change (∑ u, ∑ v, if u = v then 0 else (f u v - a)^2) = _
  simp only [point,sum_add_distrib,sum_sub_distrib,← mul_sum,k]
  have p := zero_lt_one.trans hm
  have q := sub_pos.mpr hm
  unfold a loadMean
  field_simp
  ring

variable (T : I → U → A)

/-- Loss in replacing the reciprocal joint-block weight by two marginal weights. -/
def collisionLoss : ℝ :=
  ∑ i, ∑ j, ∑ u, ∑ v, (share (joint (T i) (T j)) u v - weight (T i) u v * weight (T j) u v)

theorem collisionLoss_nonneg : 0 ≤ collisionLoss T :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun u _ => sum_nonneg fun v _ =>
    sub_nonneg.mpr (product_share (T i) (T j) u v)

theorem collisionLoss_eq : collisionLoss T =
    pairTotal T + diagonal T - ∑ u, ∑ v, (features T u v)^2 := by
  simp only [collisionLoss,sum_sub_distrib,defect_count]
  rw [gram_sum,off_split (fun i j => deficit (joint (T i) (T j)))]
  simp only [deficit_joint_self]
  rfl

/-- The tangent correction includes both variable block sizes and unused budget. -/
def correction (r : ℝ) : ℝ :=
  slope (√(count U/r)) * (count I * r - supportTotal T) + remainder T (√(count U/r))

theorem correction_nonneg {r : ℝ} (hr : 0 < r) (small : r ≤ count U)
    (budget : Budget T r) : 0 ≤ correction T r := by
  have n := Real.sqrt_nonneg (count U/r)
  have h : 1 ≤ (√(count U/r))^2 := by
    rw [Real.sq_sqrt (div_pos (hr.trans_le small) hr).le]
    exact (one_le_div hr).mpr small
  have sl := div_nonneg (mul_nonneg n (sub_nonneg.mpr h)) (by norm_num : (0:ℝ) ≤ 2)
  exact add_nonneg (mul_nonneg sl (sub_nonneg.mpr budget)) (remainder_nonneg T n)

theorem adjusted_sum {r : ℝ} (hr : 0 < r) (hm : 0 < count U) :
    (∑ u, ∑ v, features T u v) = √(count U/r) * diagonal T + correction T r := by
  have h := div_pos hm hr
  rw [feature_sum T (Real.sqrt_pos.mpr h),Real.sq_sqrt h.le]
  have cancel : count U * (count U/r)⁻¹ = r := by field_simp
  rw [cancel,correction,add_assoc]

/-- Exact decomposition before substituting any lower bound on diagonal mass. -/
theorem exact_moment {r : ℝ} (hr : 0 < r) (hm : 1 < count U) :
    pairTotal T + diagonal T = collisionLoss T + spread (features T)
       + (√(count U/r) * diagonal T + correction T r)^2 / (count U * (count U - 1)) := by
  rw [collisionLoss_eq,spread_eq _ (by simp [features,weight_diag]) hm,
    adjusted_sum T hr (zero_lt_one.trans hm)]
  ring

/-- Subtract the untruncated lower bound at any reference diagonal mass t.
    With q=r(m−1), every term on the right is nonnegative for q ≤ t ≤ S
    under the alphabet budget and r ≤ m. -/
theorem ledger {r : ℝ} (hr : 0 < r) (hm : 1 < count U) (t : ℝ) :
    pairTotal T - (t^2 / (r * (count U - 1)) - t) =
    collisionLoss T + spread (features T) +
    correction T r * (2 * √(count U/r) * diagonal T + correction T r) /
      (count U * (count U - 1)) +
    (diagonal T - t) * (diagonal T + t - r * (count U - 1)) / (r * (count U - 1)) := by
  have m := zero_lt_one.trans hm
  have n := sub_pos.mpr hm
  have h := exact_moment T hr hm
  have sq : (√(count U/r)*diagonal T + correction T r)^2 =
      count U/r * (diagonal T)^2 +
      correction T r * (2 * √(count U/r) * diagonal T + correction T r) := by
    rw [add_sq,mul_pow,Real.sq_sqrt (div_pos m hr).le]
    ring
  rw [sq] at h
  rw [eq_sub_of_add_eq h]
  field_simp
  ring

end PairDefect
