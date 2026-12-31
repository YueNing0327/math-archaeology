/-
SPDX-License-Identifier: Apache-2.0
The off-diagonal second moment of any family of columns.
-/
import PairWeights

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype I]

/-- Sum over ordered pairs of *different indices*, not different table entries. -/
def off (f : I → I → ℝ) : ℝ := ∑ i, ∑ j, if i = j then 0 else f i j

theorem off_split (f : I → I → ℝ) :
    (∑ i, ∑ j, f i j) = off f + ∑ i, f i i := by
  unfold off
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e : f i i = ∑ j, if i = j then f i j else 0 := by simp
  rw [e,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma off_mono {f g : I → I → ℝ} (e : ∀ i j, f i j ≤ g i j) : off f ≤ off g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact e _ _

theorem off_one : off (fun _ _ : I => 1) = count I * (count I - 1) := by
  have h := off_split (fun _ _ : I => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold count
  linarith

/-- Cauchy only pays for m(m−1) ordered row pairs. -/
theorem ordered_cauchy (f : U → U → ℝ) (diag : ∀ u, f u u = 0) :
    (∑ u, ∑ v, f u v)^2 ≤ count U * (count U - 1) * ∑ u, ∑ v, (f u v)^2 := by
  let a := fun p : U × U => if p.1 = p.2 then (0:ℝ) else 1
  let b := fun p : U × U => f p.1 p.2
  have e : ∑ p : U × U, a p * b p = ∑ u, ∑ v, f u v := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : u = v <;> simp [a,b,h,diag]
  have d : ∑ p : U × U, (a p)^2 = count U * (count U - 1) := by
    rw [Fintype.sum_prod_type,← off_one]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : u = v <;> simp [a,h]
  have h := sum_mul_sq_le_sq_mul_sq univ a b
  rw [e,d,Fintype.sum_prod_type] at h
  exact h

variable (T : I → U → A)

/-- Number of occupied ordered symbol pairs for the two indicated columns. -/
def pairCount (i j : I) : ℝ := occupied (joint (T i) (T j))

/-- Total off-diagonal pair defect. -/
def pairTotal : ℝ := off (fun i j => count U - pairCount T i j)

/-- Unnormalized diagonal mass. -/
def diagonal : ℝ := ∑ i, deficit (T i)

def supportTotal : ℝ := ∑ i, occupied (T i)

def features (u v : U) : ℝ := ∑ i, weight (T i) u v

def remainder (c : ℝ) : ℝ := ∑ i, dispersion (T i) c

theorem pairTotal_nonneg : 0 ≤ pairTotal T := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split
  · exact le_rfl
  · exact deficit_nonneg _

theorem diagonal_nonneg : 0 ≤ diagonal T := sum_nonneg fun _ _ => deficit_nonneg _

theorem diagonal_eq : diagonal T = count I * count U - supportTotal T := by
  simp [diagonal,deficit,supportTotal,sum_sub_distrib,count]

theorem remainder_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ remainder T c :=
  sum_nonneg fun _ _ => dispersion_nonneg _ hc

theorem feature_sum {c : ℝ} (hc : 0 < c) :
    (∑ u, ∑ v, features T u v) =
      c * diagonal T + slope c * (count I * (count U * (c^2)⁻¹) - supportTotal T)
        + remainder T c := by
  calc
    _ = ∑ i, ∑ u, ∑ v, weight (T i) u v := by
      unfold features
      rw [sum_comm (f:=fun i u => ∑ v, weight (T i) u v)]
      exact sum_congr rfl fun u _ => sum_comm
    _ = _ := by
      simp only [weight_sum _ hc,sum_add_distrib,← mul_sum,sum_sub_distrib]
      simp [count,diagonal,supportTotal,remainder]
      exact Or.inl (by ring)

/-- Expand the feature norm as all entries of the column Gram matrix. -/
theorem gram_sum : (∑ u, ∑ v, (features T u v)^2) =
    ∑ i, ∑ j, ∑ u, ∑ v, weight (T i) u v * weight (T j) u v := by
  calc
    _ = ∑ p : U × U, ∑ q : I × I, weight (T q.1) p.1 p.2 * weight (T q.2) p.1 p.2 := by
      simp only [Fintype.sum_prod_type,features,sq,sum_mul,mul_sum]
      exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type]

theorem norm_bound : (∑ u, ∑ v, (features T u v)^2) ≤ pairTotal T + diagonal T := by
  rw [gram_sum,off_split (fun i j => ∑ u, ∑ v, weight (T i) u v * weight (T j) u v)]
  apply add_le_add
  · exact off_mono (fun i j => overlap (T i) (T j))
  · exact le_of_eq (sum_congr rfl (fun i _ => by simp only [← sq,energy]))

/-- The strengthened moment inequality keeps the exact block-size dispersion
    and works at *any* positive reference c, not just √(m/r). -/
theorem moment (hm : 1 ≤ count U) {c : ℝ} (hc : 0 < c) :
    (c * diagonal T + slope c * (count I * (count U * (c^2)⁻¹) - supportTotal T)
        + remainder T c)^2 ≤
    count U * (count U - 1) * (pairTotal T + diagonal T) := by
  have h := ordered_cauchy (features T) (by simp [features,weight_diag])
  rw [feature_sum T hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_bound T)
    (mul_nonneg (zero_le_one.trans hm) (sub_nonneg.mpr hm)))

end PairDefect
