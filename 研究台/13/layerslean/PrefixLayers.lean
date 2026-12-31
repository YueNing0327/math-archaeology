/-
SPDX-License-Identifier: Apache-2.0
Finite decreasing laws as mixtures of uniform prefixes.
All indices start at zero: layer k has length k + 1.
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

open Finset

noncomputable section
namespace PrefixLayers

variable {n i : ℕ} {r : ℕ → ℝ}

/-- The uniform law on the first k + 1 entries. -/
def uniform (k i : ℕ) : ℝ := if i < k + 1 then 1 / (k + 1 : ℝ) else 0

/-- The drop in height times the width of the corresponding prefix. -/
def weight (r : ℕ → ℝ) (k : ℕ) : ℝ := (k + 1 : ℝ) * (r k - r (k + 1))

theorem uniform_mem (k i : ℕ) : uniform k i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold uniform
  split
  · refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (k + 1 : ℝ))).2 ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  · exact ⟨le_rfl, zero_le_one⟩

/-- A set of guesses sees only its intersection with the layer. -/
theorem uniform_subset (S : Finset ℕ) (k : ℕ) {f : ℝ → ℝ} (h0 : f 0 = 0) :
    ∑ i ∈ S, f (uniform k i) = (S ∩ range (k + 1)).card * f (1 / (k + 1 : ℝ)) := by
  have h : S.filter (fun i => i < k + 1) = S ∩ range (k + 1) := by
    ext i
    simp only [mem_filter, mem_range, mem_inter]
  simp only [uniform, apply_ite f, h0, ← sum_filter, h, sum_const, nsmul_eq_mul]

/-- Each prefix contributes a constant on its overlap with the layer. -/
theorem uniform_read (j k : ℕ) {f : ℝ → ℝ} (h0 : f 0 = 0) :
    ∑ i ∈ range j, f (uniform k i) = (min j (k + 1) : ℕ) * f (1 / (k + 1 : ℝ)) := by
  rw [uniform_subset (range j) k h0, range_inter_range, card_range]

/-- Guessing the first j entries of a uniform layer, in an ambient law of length n. -/
theorem uniform_prefix {k : ℕ} (hk : k < n) (j : ℕ) :
    ∑ i ∈ range (min j n), uniform k i = min ((j : ℝ) / (k + 1 : ℝ)) 1 := by
  have hp : 0 < (k + 1 : ℝ) := by positivity
  rw [uniform_read (min j n) k (f := fun x => x) rfl, min_assoc,
    min_eq_right (show k + 1 ≤ n from hk), Nat.cast_min, Nat.cast_add, Nat.cast_one,
    ← mul_div_assoc, mul_one, ← min_div_div_right hp.le, div_self hp.ne']

/-- Uniform prefixes are themselves admissible decreasing laws. -/
theorem uniform_law {k : ℕ} (hk : k < n) :
    uniform k n = 0 ∧ (∀ i < n, uniform k (i + 1) ≤ uniform k i) ∧
      ∑ i ∈ range n, uniform k i = 1 := by
  refine ⟨ite_eq_right (not_lt.mpr hk), ?_, ?_⟩
  · intro i _
    by_cases h : i + 1 < k + 1
    · rw [uniform, uniform, ite_eq_left h, ite_eq_left ((Nat.lt_succ_self i).trans h)]
    · rw [uniform, ite_eq_right h]
      exact (uniform_mem k i).1
  · rw [uniform_read n k (f := fun x => x) rfl, min_eq_right (show k + 1 ≤ n from hk),
      Nat.cast_add, Nat.cast_one, mul_one_div_cancel (by positivity)]

/-- Telescoping r(max i k) gives the decomposition, without using monotonicity. -/
theorem recompose (hend : r n = 0) (hi : i ≤ n) :
    r i = ∑ k ∈ range n, weight r k * uniform k i := by
  calc
    r i = ∑ k ∈ range n, (r (max i k) - r (max i (k + 1))) := by
      simpa only [max_eq_left (Nat.zero_le i), max_eq_right hi, hend, sub_zero]
        using (sum_range_sub' (fun k => r (max i k)) n).symm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : i ≤ k
      · rw [max_eq_right h, max_eq_right (h.trans (Nat.le_succ k)), weight, uniform,
          ite_eq_left (Nat.lt_succ_of_le h), mul_right_comm, mul_one_div_cancel (by positivity), one_mul]
      · have hki : k < i := Nat.lt_of_not_ge h
        rw [max_eq_left hki.le, max_eq_left (Nat.succ_le_of_lt hki), uniform,
          ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hki)), mul_zero, sub_self]

/-- Exact mass of the first j entries, also valid for j > n by truncation. -/
theorem prefix_mass (hend : r n = 0) (j : ℕ) :
    ∑ i ∈ range (min j n), r i =
      ∑ k ∈ range n, weight r k * min ((j : ℝ) / (k + 1 : ℝ)) 1 := by
  calc
    _ = ∑ i ∈ range (min j n), ∑ k ∈ range n, weight r k * uniform k i := by
      refine sum_congr rfl fun i hi => recompose hend ?_
      exact ((mem_range.mp hi).le.trans (min_le_right _ _))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_sum, uniform_prefix (mem_range.mp hk)]

theorem weights_probability (hend : r n = 0) (hdec : ∀ k < n, r (k + 1) ≤ r k)
    (htotal : ∑ i ∈ range n, r i = 1) :
    (∀ k ∈ range n, 0 ≤ weight r k) ∧ ∑ k ∈ range n, weight r k = 1 := by
  constructor
  · exact fun k hk => mul_nonneg (by positivity : 0 ≤ (k + 1 : ℝ))
      (sub_nonneg.mpr (hdec k (mem_range.mp hk)))
  · have h := prefix_mass hend n
    rw [min_self, htotal] at h
    refine Eq.trans ?_ h.symm
    refine sum_congr rfl fun k hk => ?_
    have hkn : k + 1 ≤ n := mem_range.mp hk
    have hle : (1 : ℝ) ≤ n / (k + 1 : ℝ) := by
      rw [le_div_iff₀ (by positivity : 0 < (k + 1 : ℝ)), one_mul]
      exact_mod_cast hkn
    rw [min_eq_right hle, mul_one]

/-- Any set of at most j guesses has no larger mass than the prefix. -/
theorem prefix_optimal (hend : r n = 0) (hdec : ∀ k < n, r (k + 1) ≤ r k)
    {S : Finset ℕ} {j : ℕ} (hS : S ⊆ range n) (hj : S.card ≤ j) :
    ∑ i ∈ S, r i ≤ ∑ i ∈ range (min j n), r i := by
  rw [prefix_mass hend]
  calc
    _ = ∑ i ∈ S, ∑ k ∈ range n, weight r k * uniform k i := by
      exact sum_congr rfl fun i hi => recompose hend (mem_range.mp (hS hi)).le
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      have hw : 0 ≤ weight r k :=
        mul_nonneg (by positivity : 0 ≤ (k + 1 : ℝ)) (sub_nonneg.mpr (hdec k hk'))
      rw [← mul_sum, ← uniform_prefix hk', uniform_subset S k (f := fun x => x) rfl,
        uniform_read _ _ (f := fun x => x) rfl]
      apply mul_le_mul_of_nonneg_left _ hw
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      exact le_min (le_min ((card_le_card inter_subset_left).trans hj)
        ((card_le_card (inter_subset_left.trans hS)).trans (card_range n).le))
        ((card_le_card inter_subset_right).trans (card_range (k + 1)).le)

/-- Jensen applied to each coordinate, then summed over the whole law. -/
theorem concave_bound (hend : r n = 0) (hdec : ∀ k < n, r (k + 1) ≤ r k)
    (htotal : ∑ i ∈ range n, r i = 1) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) (h0 : f 0 = 0) :
    ∑ k ∈ range n, weight r k * ((k + 1 : ℝ) * f (1 / (k + 1 : ℝ))) ≤
      ∑ i ∈ range n, f (r i) := by
  obtain ⟨hnonneg, hsum⟩ := weights_probability hend hdec htotal
  calc
    _ = ∑ k ∈ range n, ∑ i ∈ range n, weight r k * f (uniform k i) := by
      refine sum_congr rfl fun k hk => ?_
      have hkn : k + 1 ≤ n := mem_range.mp hk
      rw [← mul_sum, uniform_read n k h0, min_eq_right hkn, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [recompose hend (mem_range.mp hi).le]
      simpa only [smul_eq_mul] using
        hf.le_map_sum (p := fun k => uniform k i) hnonneg hsum (fun k _ => uniform_mem k i)

end PrefixLayers
