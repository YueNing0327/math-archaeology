/-
SPDX-License-Identifier: Apache-2.0
A finite alternative to constructing an infinite geometric mixing measure.
The harmonic exponential is completely monotone on every integer interval.
-/
import GibbsUpper
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Finset Filter
open scoped Topology
noncomputable section
namespace HarmonicMenu

/-- Forward difference with the decreasing sign convention. -/
def gap (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => f j
  | k+1, j => gap f k j - gap f k (j+1)

def CM (N : ℕ) (f : ℕ → ℝ) := ∀ k j, j + k ≤ N → 0 ≤ gap f k j

theorem gap_diff (f : ℕ → ℝ) (k j : ℕ) :
    gap f (k+1) j = gap (fun i => f i - f (i+1)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [gap,ih,ih,gap]

theorem gap_shift (f : ℕ → ℝ) (k j : ℕ) :
    gap (fun i => f (i+1)) k j = gap f k (j+1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [gap,ih,ih,gap]

theorem gap_add (f g : ℕ → ℝ) (k j : ℕ) :
    gap (fun i => f i + g i) k j = gap f k j + gap g k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [gap,ih,ih,gap,gap]; ring

theorem gap_scale (a : ℝ) (f : ℕ → ℝ) (k j : ℕ) :
    gap (fun i => a * f i) k j = a * gap f k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [gap,ih,ih,gap,mul_sub]

theorem CM.prev {N : ℕ} {f : ℕ → ℝ} (hf : CM (N+1) f) : CM N f :=
  fun k j hj => hf k j (hj.trans (Nat.le_succ _))

theorem CM.tail {N : ℕ} {f : ℕ → ℝ} (hf : CM (N+1) f) : CM N (fun i => f (i+1)) :=
  fun k j hj => by rw [gap_shift]; exact hf _ _ (by omega)

theorem CM.diff {N : ℕ} {f : ℕ → ℝ} (hf : CM (N+1) f) : CM N (fun i => f i - f (i+1)) :=
  fun k j hj => by rw [← gap_diff]; exact hf _ _ (by omega)

/-- A product rule preserving complete monotonicity. -/
theorem CM.mul {N : ℕ} {f g : ℕ → ℝ} (hf : CM N f) (hg : CM N g) :
    CM N (fun i => f i * g i) := by
  induction N generalizing f g with
  | zero =>
    intro k j h
    have hk : k = 0 := by omega
    subst k
    exact mul_nonneg (hf 0 j h) (hg 0 j h)
  | succ N ih =>
    intro k j h
    cases k with
    | zero => exact mul_nonneg (hf 0 j h) (hg 0 j h)
    | succ k =>
      have he : (fun i => f i * g i - f (i+1) * g (i+1)) =
          (fun i => (f i - f (i+1)) * g i + f (i+1) * (g i - g (i+1))) := by
        funext i
        ring
      rw [gap_diff,he,gap_add (fun i => (f i - f (i+1)) * g i)
        (fun i => f (i+1) * (g i - g (i+1)))]
      exact add_nonneg (ih hf.diff hg.prev k j (by omega))
        (ih hf.tail hg.diff k j (by omega))

theorem CM.pow {N : ℕ} {f : ℕ → ℝ} (hf : CM N f) (m : ℕ) : CM N (fun i => f i ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    intro k j _
    cases k with
    | zero => exact zero_le_one
    | succ k =>
      have hc (l : ℕ) : ∀ i, gap (fun _ => 1) l i = gap (fun _ => 1) l 0 := by
        induction l with
        | zero => intro i; rfl
        | succ l hl => intro i; rw [gap,gap,hl i,hl (i+1),hl 1]
      rw [gap,hc k j,hc k (j+1),sub_self]
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul hf

/-- Closed form for differences of the harmonic increments. -/
theorem recip_gap (k j : ℕ) :
    gap (fun i => 1 / (i + 1 : ℝ)) k j =
      (k.factorial : ℝ) * j.factorial / (j+k+1).factorial := by
  induction k generalizing j with
  | zero =>
    have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [gap, Nat.add_zero, Nat.factorial_zero, Nat.factorial_succ]
    push_cast
    field_simp
  | succ k ih =>
    have h0 : (0 : ℝ) < (j+k+1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [gap,ih,ih,show j+1+k+1 = (j+k+1)+1 by omega,
      show j+(k+1)+1 = (j+k+1)+1 by omega, Nat.factorial_succ (j+k+1),
      Nat.factorial_succ j,Nat.factorial_succ k]
    push_cast
    field_simp
    ring

theorem cm_affine {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (hN : a*h N ≤ 1) :
    CM N (fun i => 1 - a*h i) := by
  intro k j hj
  cases k with
  | zero =>
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (h_strict.monotone hj) ha).trans hN)
  | succ k =>
    have he : (fun i => (1 - a*h i) - (1 - a*h (i+1))) =
        (fun i : ℕ => a * (1 / (i + 1 : ℝ))) := by
      funext i
      rw [h_step]
      ring
    rw [gap_diff,he,gap_scale a (fun i => 1 / (i+1 : ℝ)),recip_gap]
    exact mul_nonneg ha (by positivity)

theorem gap_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (ht : ∀ i, Tendsto (fun m => f m i) atTop (𝓝 (g i))) (k j : ℕ) :
    Tendsto (fun m => gap (f m) k j) atTop (𝓝 (gap g k j)) := by
  induction k generalizing j with
  | zero => exact ht j
  | succ k ih =>
    simp only [gap]
    exact (ih j).sub (ih (j+1))

/-- On every finite interval, use the positive Euler approximants to exp.
Only finitely many differences are needed at a time, with no discretization of l. -/
theorem cm_term {l : ℝ} (hl : 0 ≤ l) (N : ℕ) : CM N (term l) := by
  let f := fun (m i : ℕ) => (1 - l / m * h i)^m
  have ht (i) : Tendsto (fun m => f m i) atTop (𝓝 (term l i)) := by
    refine (Real.tendsto_one_add_div_pow_exp (-l * h i)).congr' ?_
    exact Eventually.of_forall fun m => by dsimp only [f]; rw [div_mul_eq_mul_div,neg_mul,neg_div,sub_eq_add_neg]
  intro k j hj
  refine ge_of_tendsto (gap_limit ht k j) ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (eventually_gt_atTop (l*h N))] with m hm
  have hm' : (0 : ℝ) < m := (mul_nonneg hl (h_nonneg N)).trans_lt hm
  have ha : l / m * h N ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm',one_mul]
    exact hm.le
  exact (cm_affine (div_nonneg hl hm'.le) ha).pow m k j hj

end HarmonicMenu
