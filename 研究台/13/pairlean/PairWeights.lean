/-
SPDX-License-Identifier: Apache-2.0
Square-root normalization of block incidences and the exact remainder of a tangent bound.
-/
import PairCounts

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A B : Type*} [Fintype U]

/-- One feature per ordered pair of different row indices. -/
def weight (g : U → A) (u v : U) : ℝ :=
  if u ≠ v ∧ g v = g u then (√(mass g u))⁻¹ else 0

lemma weight_diag (g : U → A) (u : U) : weight g u u = 0 := by simp [weight]

lemma weight_nonneg (g : U → A) (u v : U) : 0 ≤ weight g u v := by
  unfold weight
  split <;> positivity

/-- The joint block is contained in each marginal block. -/
lemma geometric (g : U → A) (h : U → B) (u : U) :
    mass (joint g h) u ≤ √(mass g u) * √(mass h u) := by
  have e := mass_joint_le g h u
  calc
    _ = √(mass (joint g h) u) * √(mass (joint g h) u) :=
      (Real.mul_self_sqrt (mass_pos _ _).le).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt e.1) (Real.sqrt_le_sqrt e.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma product_share (g : U → A) (h : U → B) (u v : U) :
    weight g u v * weight h u v ≤ share (joint g h) u v := by
  by_cases e : u = v
  · subst v
    simp [weight_diag,share]
  have w := inv_anti₀ (mass_pos (joint g h) u) (geometric g h u)
  rw [mul_inv] at w
  by_cases eg : g v = g u
  · by_cases eh : h v = h u
    · simpa [weight,share,joint,e,eg,eh] using w
    · simp [weight,share,joint,eh]
  · simp [weight,share,joint,eg]

/-- Off-diagonal Gram entries are bounded by the observed pair defect. -/
theorem overlap (g : U → A) (h : U → B) :
    (∑ u, ∑ v, weight g u v * weight h u v) ≤ deficit (joint g h) := by
  rw [← defect_count]
  exact sum_le_sum (fun u _ => sum_le_sum fun v _ => product_share g h u v)

/-- The estimate on the diagonal is exact. -/
theorem energy (g : U → A) : (∑ u, ∑ v, (weight g u v)^2) = deficit g := by
  rw [← defect_count]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold weight share
  split
  · rw [inv_pow,Real.sq_sqrt (mass_pos _ _).le]
  · norm_num

def slope (c : ℝ) : ℝ := c * (c^2-1) / 2

/-- Nonnegative curvature loss. It vanishes for a block of size c². -/
def gap (x c : ℝ) : ℝ := (x-c)^2 * (2*c*x+c^2+1) / (2*c*x^2)

theorem tangent_identity {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    (x^2-1) * x⁻¹ =
    c*(1-(x^2)⁻¹) + slope c * ((c^2)⁻¹-(x^2)⁻¹) + gap x c := by
  unfold slope gap
  field_simp
  ring

lemma gap_nonneg {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) : 0 ≤ gap x c := by
  unfold gap
  positivity

def dispersion (g : U → A) (c : ℝ) : ℝ := ∑ u, gap (√(mass g u)) c

theorem dispersion_nonneg (g : U → A) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ dispersion g c :=
  sum_nonneg fun _ _ => gap_nonneg (Real.sqrt_nonneg _) hc

/-- Exact lower-bound certificate at any positive reference square root c. -/
theorem weight_sum (g : U → A) {c : ℝ} (hc : 0 < c) :
    (∑ u, ∑ v, weight g u v) =
    c * deficit g + slope c * (count U * (c^2)⁻¹ - occupied g) + dispersion g c := by
  have point (u : U) : (∑ v, weight g u v) =
      c*(1-(mass g u)⁻¹) + slope c * ((c^2)⁻¹-(mass g u)⁻¹) + gap (√(mass g u)) c := by
    unfold weight
    rw [same_block_sum]
    have h := tangent_identity (Real.sqrt_pos.mpr (mass_pos g u)) hc
    rw [Real.sq_sqrt (mass_pos _ _).le] at h
    exact h
  simp only [point,sum_add_distrib,← mul_sum,sum_sub_distrib,reciprocal_sum]
  simp [count,deficit,dispersion]

end PairDefect
