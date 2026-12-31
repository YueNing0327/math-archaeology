/-
SPDX-License-Identifier: Apache-2.0
Harmonic costs of geometric first hits. Index j denotes j misses before success.
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

open Finset Filter
noncomputable section
namespace HarmonicMenu

def h (i : ℕ) : ℝ := harmonic i

@[simp] theorem h_zero : h 0 = 0 := by simp [h]

theorem h_step (i : ℕ) : h (i + 1) = h i + 1 / (i + 1 : ℝ) := by
  simp [h,harmonic_succ]

theorem h_strict : StrictMono h := strictMono_nat_of_lt_succ fun i => by
  rw [h_step]
  exact lt_add_of_pos_right _ (by positivity)

theorem h_nonneg (i : ℕ) : 0 ≤ h i := h_zero ▸ h_strict.monotone (Nat.zero_le i)

theorem h_le (i : ℕ) : h i ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h_step, Nat.cast_add, Nat.cast_one]
    exact add_le_add ih ((div_le_iff₀ (by positivity : (0 : ℝ) < i + 1)).2
      (by rw [one_mul]; exact le_add_of_nonneg_left (Nat.cast_nonneg i)))

theorem h_log (i : ℕ) : Real.log (i + 1 : ℝ) ≤ h i := by
  simpa only [Nat.cast_add,Nat.cast_one,h] using log_add_one_le_harmonic i

theorem h_top : Tendsto h atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ i : ℕ, Real.log (i : ℝ) ≤ h i := by
    intro i
    by_cases hz : i = 0
    · simp [hz]
    exact (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans (h_log i)
  exact tendsto_atTop_mono hl ht

/-- Distribution of the number of failures before the first success. -/
def arrival (s : ℝ) (j : ℕ) : ℝ := s * (1 - s) ^ j

variable {s : ℝ}

theorem arrival_sum (hs : 0 < s) (h1 : s ≤ 1) : HasSum (arrival s) 1 := by
  unfold arrival
  simpa only [sub_sub_cancel, mul_inv_cancel₀ hs.ne'] using
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr h1) (sub_lt_self 1 hs)).mul_left s

theorem arrival_nonneg (hs : 0 ≤ s) (h1 : s ≤ 1) (j : ℕ) : 0 ≤ arrival s j :=
  mul_nonneg hs (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Expected terminal cost conditional on i earlier misses. -/
def value (s : ℝ) (i : ℕ) := ∑' j, arrival s j * h (i+j)

theorem cost_summable (hs : 0 < s) (h1 : s ≤ 1) (i : ℕ) :
    Summable (fun j => h (i+j) * (1 - s) ^ j) := by
  have hr := sub_nonneg.mpr h1
  have ht := sub_lt_self 1 hs
  have hgeom := (hasSum_geometric_of_lt_one hr ht).summable
  have hlin : Summable (fun j : ℕ => (j : ℝ) * (1 - s)^j) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 (r := 1-s)
      (by rwa [Real.norm_eq_abs,abs_of_nonneg hr]))
  refine Summable.of_nonneg_of_le (f := fun j : ℕ => (i : ℝ) * (1-s)^j + (j : ℝ) * (1-s)^j)
    (fun j => mul_nonneg (h_nonneg _) (pow_nonneg hr _)) ?_ ((hgeom.mul_left (i : ℝ)).add hlin)
  intro j
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (h_le _) (pow_nonneg hr _)

theorem value_summable (hs : 0 < s) (h1 : s ≤ 1) (i : ℕ) :
    Summable (fun j => arrival s j * h (i+j)) := by
  refine ((cost_summable hs h1 i).mul_left s).congr ?_
  intro j
  unfold arrival
  ring

theorem value_lower (hs : 0 < s) (h1 : s ≤ 1) (i : ℕ) : h i ≤ value s i := by
  have he := (arrival_sum hs h1).mul_right (h i)
  rw [one_mul] at he
  rw [value, ← he.tsum_eq]
  exact he.summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (h_strict.monotone (Nat.le_add_right _ _))
      (arrival_nonneg hs.le h1 _)) (value_summable hs h1 i)

theorem value_step (hs : 0 < s) (h1 : s ≤ 1) (i : ℕ) :
    value s i = s * h i + (1-s) * value s (i+1) := by
  rw [value, (value_summable hs h1 i).tsum_eq_zero_add, value, ← tsum_mul_left]
  simp only [arrival, pow_zero, Nat.add_zero, mul_one]
  congr 1
  exact tsum_congr fun j => by rw [pow_succ, ← Nat.add_assoc, Nat.add_right_comm i j 1]; ring

theorem value_lt_next (hs : 0 < s) (h1 : s ≤ 1) (i : ℕ) : value s i < value s (i+1) := by
  have hlt := (h_strict (Nat.lt_succ_self i)).trans_le (value_lower hs h1 (i+1))
  rw [value_step hs h1 i]
  linarith only [mul_lt_mul_of_pos_left hlt hs]

/-- Summation by parts turns the geometric law into the log series. -/
theorem first_hit_harmonic (hs : 0 < s) (h1 : s ≤ 1) :
    HasSum (fun j => arrival s j * h j) (-Real.log s) := by
  have H : Summable (fun j => h j * (1-s)^j) := by
    simpa only [Nat.zero_add] using cost_summable hs h1 0
  have H' := (hasSum_nat_add_iff' 1).mpr H.hasSum
  simp only [sum_range_one,h_zero,zero_mul,sub_zero] at H'
  have G := H'.sub (H.hasSum.mul_left (1-s))
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1-s)
    (by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; exact sub_lt_self 1 hs)
  rw [sub_sub_cancel] at hl
  have hlog : s * (∑' j, h j * (1-s)^j) = -Real.log s := by
    refine Eq.trans (b := (∑' j, h j * (1-s)^j) - (1-s) * (∑' j, h j * (1-s)^j)) (by ring) ?_
    refine G.unique ?_
    refine hl.congr_fun ?_
    intro j
    rw [h_step, pow_succ]
    ring
  rw [← hlog]
  refine (H.hasSum.mul_left s).congr_fun ?_
  intro j
  unfold arrival
  ring

theorem value_zero (hs : 0 < s) (h1 : s ≤ 1) : value s 0 = -Real.log s := by
  simpa only [value, Nat.zero_add] using (first_hit_harmonic hs h1).tsum_eq

end HarmonicMenu
