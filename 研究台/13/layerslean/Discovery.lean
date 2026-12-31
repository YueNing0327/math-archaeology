/-
SPDX-License-Identifier: Apache-2.0
Concavity of x ↦ x · φ(s / x), including x = 0, and the exponential specialization.
-/
import PrefixLayers
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

open Finset
noncomputable section
namespace PrefixLayers

/-- The perspective at fixed nonnegative s. At x = 0 the value is defined to be zero
by the outer factor, regardless of φ(0). -/
def perspective (φ : ℝ → ℝ) (s x : ℝ) : ℝ := x * φ (s / x)

theorem perspective_zero (φ : ℝ → ℝ) (s : ℝ) : perspective φ s 0 = 0 := by
  simp [perspective]

/-- At zero we can lose part of the numerator, but never increase it. -/
private theorem budget_piece {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : x * (s / x) ≤ s := by
  by_cases hx : x = 0
  · simpa only [hx, zero_mul] using hs
  · exact le_of_eq (mul_div_cancel₀ s hx)

/-- No derivative or limiting argument at zero is required. -/
theorem perspective_concave {φ : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (hm : MonotoneOn φ (Set.Ici 0))
    {s : ℝ} (hs : 0 ≤ s) : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (perspective φ s) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul, perspective]
  have hax := mul_nonneg ha hx
  have hby := mul_nonneg hb hy
  let z := a * x + b * y
  have hz : 0 ≤ z := add_nonneg hax hby
  rcases hz.eq_or_lt with hzero | hpos
  · have h₁ : a * x = 0 := le_antisymm ((le_add_of_nonneg_right hby).trans hzero.ge) hax
    have h₂ : b * y = 0 := le_antisymm ((le_add_of_nonneg_left hax).trans hzero.ge) hby
    simp only [← mul_assoc, h₁, h₂, zero_mul, add_zero, le_refl]
  let u := a * x / z
  let v := b * y / z
  have hu : 0 ≤ u := div_nonneg hax hz
  have hv : 0 ≤ v := div_nonneg hby hz
  have huv : u + v = 1 := by
    rw [show u + v = z / z from (add_div _ _ _).symm, div_self hpos.ne']
  have hsx := div_nonneg hs hx
  have hsy := div_nonneg hs hy
  have hmix : u * (s / x) + v * (s / y) ≤ s / z := by
    dsimp only [u, v]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hz
    rw [mul_assoc, mul_assoc b]
    calc
      _ ≤ a * s + b * s := add_le_add (mul_le_mul_of_nonneg_left (budget_piece hs x) ha)
        (mul_le_mul_of_nonneg_left (budget_piece hs y) hb)
      _ = s := by rw [← add_mul, hab, one_mul]
  have hJ := hc.2 (Set.mem_Ici.mpr hsx) (Set.mem_Ici.mpr hsy) hu hv huv
  simp only [smul_eq_mul] at hJ
  have hmono := hm (Set.mem_Ici.mpr (add_nonneg (mul_nonneg hu hsx) (mul_nonneg hv hsy)))
    (Set.mem_Ici.mpr (div_nonneg hs hz)) hmix
  calc
    _ = z * (u * φ (s / x) + v * φ (s / y)) := by
      dsimp only [u, v]
      rw [mul_add, ← mul_assoc z, ← mul_assoc z, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', mul_assoc, mul_assoc b]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hJ.trans hmono) hz

/-- At a uniform layer the perspective sum simplifies exactly. -/
theorem perspective_uniform (φ : ℝ → ℝ) (s : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * perspective φ s (1 / (k + 1 : ℝ)) = φ ((k + 1 : ℝ) * s) := by
  rw [perspective, ← mul_assoc (k + 1 : ℝ), mul_one_div_cancel (by positivity), one_mul,
    one_div, div_inv_eq_mul, mul_comm s]

/-- All nondecreasing concave responses on the nonnegative ray share one layer bound. -/
theorem perspective_bound {n : ℕ} {r : ℕ → ℝ} (hend : r n = 0)
    (hdec : ∀ k < n, r (k + 1) ≤ r k) (htotal : ∑ i ∈ range n, r i = 1)
    {φ : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hm : MonotoneOn φ (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    ∑ k ∈ range n, weight r k * φ ((k + 1 : ℝ) * s) ≤
      ∑ i ∈ range n, r i * φ (s / r i) := by
  have hf := (perspective_concave hc hm hs).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  refine le_trans (le_of_eq ?_) (concave_bound hend hdec htotal hf (perspective_zero φ s))
  exact sum_congr rfl fun k _ => congrArg (weight r k * ·) (perspective_uniform φ s k).symm

/-- The Poisson discovery response, with the zero-mass contribution equal to zero. -/
def discovery (s x : ℝ) : ℝ := x * (1 - Real.exp (-(s / x)))

theorem discovery_zero (s : ℝ) : discovery s 0 = 0 := perspective_zero (fun t => 1 - Real.exp (-t)) s

theorem response_concave :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => 1 - Real.exp (-t)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul, mul_neg, ← neg_add] at h
  simp only [smul_eq_mul]
  linarith only [h, hab]

theorem response_monotone :
    MonotoneOn (fun t : ℝ => 1 - Real.exp (-t)) (Set.Ici 0) := by
  intro x _ y _ hxy
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1

theorem discovery_concave {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (discovery s) :=
  perspective_concave response_concave response_monotone hs

theorem discovery_bound {n : ℕ} {r : ℕ → ℝ} (hend : r n = 0)
    (hdec : ∀ k < n, r (k + 1) ≤ r k) (htotal : ∑ i ∈ range n, r i = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∑ k ∈ range n, weight r k * (1 - Real.exp (-((k + 1 : ℝ) * s))) ≤
      ∑ i ∈ range n, r i * (1 - Real.exp (-(s / r i))) :=
  perspective_bound hend hdec htotal response_concave response_monotone hs

end PrefixLayers
