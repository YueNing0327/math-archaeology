/-
SPDX-License-Identifier: Apache-2.0
Exact reduction of a universal supporting inequality to the uniform layers.
-/
import Discovery

open Finset
namespace PrefixLayers

variable {n j : ℕ} {a b c : ℝ}

/-- An affine supporting bound holds for every decreasing law of length n if and only
if it holds on all n uniform prefixes. The coefficient of the guess mass is unrestricted. -/
theorem support_iff {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (h0 : f 0 = 0) (hb : 0 ≤ b) :
    (∀ r : ℕ → ℝ, r n = 0 → (∀ i < n, r (i + 1) ≤ r i) → ∑ i ∈ range n, r i = 1 →
      c ≤ a * (∑ i ∈ range (min j n), r i) + b * ∑ i ∈ range n, f (r i)) ↔
    (∀ k < n, c ≤ a * min ((j : ℝ) / (k + 1 : ℝ)) 1 +
      b * ((k + 1 : ℝ) * f (1 / (k + 1 : ℝ)))) := by
  constructor
  · intro h k hk
    obtain ⟨hend, hdec, htotal⟩ := uniform_law hk
    have htest := h (uniform k) hend hdec htotal
    rw [uniform_prefix hk, uniform_read n k h0, min_eq_right (show k + 1 ≤ n from hk),
      Nat.cast_add, Nat.cast_one] at htest
    exact htest
  · intro h r hend hdec htotal
    obtain ⟨hnonneg, hsum⟩ := weights_probability hend hdec htotal
    rw [prefix_mass hend j]
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (concave_bound hend hdec htotal hf h0) hb))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    calc
      c = ∑ k ∈ range n, weight r k * c := by rw [← sum_mul, hsum, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun k hk => ?_
        rw [mul_left_comm a, mul_left_comm b, ← mul_add]
        exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (hnonneg k hk)

/-- In particular, c − b · discovery is a lower bound for the best j-guess probability
exactly when the same bound is valid at each uniform prefix. -/
theorem discovery_floor_iff {s : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (∀ r : ℕ → ℝ, r n = 0 → (∀ i < n, r (i + 1) ≤ r i) → ∑ i ∈ range n, r i = 1 →
      c - b * (∑ i ∈ range n, r i * (1 - Real.exp (-(s / r i)))) ≤
        ∑ i ∈ range (min j n), r i) ↔
    (∀ k < n, c ≤ min ((j : ℝ) / (k + 1 : ℝ)) 1 +
      b * (1 - Real.exp (-((k + 1 : ℝ) * s)))) := by
  have hf := (discovery_concave hs).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  have hrewrite : ∀ k : ℕ, (k + 1 : ℝ) * discovery s (1 / (k + 1 : ℝ)) =
      1 - Real.exp (-((k + 1 : ℝ) * s)) :=
    perspective_uniform (fun t => 1 - Real.exp (-t)) s
  have h := support_iff (n := n) (j := j) (a := 1) (c := c) hf (discovery_zero s) hb
  simp only [one_mul, hrewrite] at h
  simpa only [sub_le_iff_le_add, discovery] using h

end PrefixLayers
