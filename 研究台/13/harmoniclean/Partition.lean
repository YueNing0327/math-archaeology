/-
SPDX-License-Identifier: Apache-2.0
The harmonic partition function, its domain and uniform approximation of
its lower envelope by finite partitions on bounded slope intervals.
-/
import HitCost
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset Filter
open scoped Topology
noncomputable section
namespace HarmonicMenu

def term (l : ℝ) (i : ℕ) := Real.exp (-l * h i)
def part (n : ℕ) (l : ℝ) := ∑ i ∈ range n, term l i
def Z (l : ℝ) := ∑' i, term l i

theorem term_pos (l : ℝ) (i : ℕ) : 0 < term l i := Real.exp_pos _
@[simp] theorem term_zero (l : ℝ) : term l 0 = 1 := by simp [term]

theorem term_anti {l r : ℝ} (hle : l ≤ r) (i : ℕ) : term r i ≤ term l i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) (h_nonneg _))

theorem part_step (n : ℕ) (l : ℝ) : part (n+1) l = part n l + term l n :=
  sum_range_succ _ _

theorem part_mono (l : ℝ) {i j : ℕ} (hij : i ≤ j) : part i l ≤ part j l :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hij) (fun _ _ _ => (term_pos _ _).le)

theorem part_one {n : ℕ} (hn : 0 < n) (l : ℝ) : 1 ≤ part n l := by
  have h := part_mono l (show 1 ≤ n from hn)
  simpa only [part,sum_range_one,term_zero] using h

theorem part_pos {n : ℕ} (hn : 0 < n) (l : ℝ) : 0 < part n l :=
  zero_lt_one.trans_le (part_one hn l)

theorem part_le_card (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : part n l ≤ n := by
  calc
    _ ≤ ∑ _ ∈ range n, (1 : ℝ) := sum_le_sum fun i _ =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (h_nonneg i))
    _ = _ := by simp

theorem summable_term {l : ℝ} (hl : 1 < l) : Summable (term l) := by
  have hsum := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hl)
  refine hsum.of_nonneg_of_le (fun i => (term_pos l i).le) (fun i => ?_)
  rw [Real.rpow_def_of_pos (by positivity),one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log _) l, ← neg_mul]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (zero_le_one.trans hl.le))
  simpa only [Nat.cast_add,Nat.cast_one] using h_log i

theorem part_le_Z (n : ℕ) {l : ℝ} (hl : 1 < l) : part n l ≤ Z l :=
  (summable_term hl).sum_le_tsum _ (fun i _ => (term_pos l i).le)

theorem Z_one {l : ℝ} (hl : 1 < l) : 1 ≤ Z l := (part_one one_pos l).trans (part_le_Z 1 hl)

theorem Z_pos {l : ℝ} (hl : 1 < l) : 0 < Z l := zero_lt_one.trans_le (Z_one hl)

theorem part_continuous (n : ℕ) : Continuous (part n) := by
  unfold part term
  exact continuous_finsetSum _ fun i _ => (continuous_id.neg.mul continuous_const).rexp

theorem slow_large {l : ℝ} (hl : l ≤ 1) (R : ℝ) : ∃ n : ℕ, R < part (n+1) l := by
  obtain ⟨N,hN⟩ := (h_top.eventually (eventually_gt_atTop (R * Real.exp 1))).exists
  have hbound (n : ℕ) : h n ≤ part n l * Real.exp 1 := by
    induction n with
    | zero => simp [part]
    | succ i ih =>
      rw [h_step, part_step, add_mul]
      apply add_le_add ih
      have he : h i ≤ 1 + Real.log (i + 1 : ℝ) := by
        have hu := harmonic_le_one_add_log (i+1)
        rw [Nat.cast_add,Nat.cast_one] at hu
        exact (h_strict (Nat.lt_succ_self i)).le.trans hu
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (term_anti hl i) (Real.exp_pos 1).le)
      rw [term,← Real.exp_add,one_div,← Real.exp_log (by positivity : (0 : ℝ) < i + 1),
          ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith only [he]
  exact ⟨N,(mul_lt_mul_iff_left₀ (Real.exp_pos 1)).mp
    (hN.trans_le ((hbound N).trans
      (mul_le_mul_of_nonneg_right (part_mono l (Nat.le_succ N)) (Real.exp_pos _).le)))⟩

theorem summable_iff (l : ℝ) : Summable (term l) ↔ 1 < l := by
  refine ⟨fun hs => ?_,summable_term⟩
  by_contra! hl
  obtain ⟨N,hN⟩ := slow_large hl (Z l)
  exact hN.not_ge (hs.sum_le_tsum _ fun i _ => (term_pos _ _).le)

def prices (t : ℝ) := {v : ℝ | ∃ l : ℝ, 1 < l ∧ l*t + Real.log (Z l) = v}
def envelope (t : ℝ) := sInf (prices t)

theorem prices_ne (t : ℝ) : (prices t).Nonempty := ⟨_,2,one_lt_two,rfl⟩

theorem envelope_le {t : ℝ} (ht : 0 ≤ t) {l : ℝ} (hl : 1 < l) :
    envelope t ≤ l*t + Real.log (Z l) := by
  have hb : BddBelow (prices t) := by
    refine ⟨0,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact add_nonneg (mul_nonneg (zero_le_one.trans hr.le) ht) (Real.log_nonneg (Z_one hr))
  exact csInf_le hb ⟨_,hl,rfl⟩

theorem lower_envelope {t x : ℝ}
    (hx : ∀ l : ℝ, 1 < l → x ≤ l*t + Real.log (Z l)) : x ≤ envelope t := by
  apply le_csInf (prices_ne _)
  rintro _ ⟨l,hl,rfl⟩
  exact hx l hl

theorem envelope_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ envelope t :=
  lower_envelope fun _ hl => add_nonneg (mul_nonneg (zero_le_one.trans hl.le) ht)
    (Real.log_nonneg (Z_one hl))

theorem partition_limit {t l : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, envelope t - ε < l*t + Real.log (part (n+1) l) := by
  rcases le_or_gt l 1 with hl|hl
  · obtain ⟨n,hn⟩ := slow_large hl (Real.exp (envelope t - ε - l*t))
    have h := Real.log_lt_log (Real.exp_pos _) hn
    rw [Real.log_exp] at h
    exact ⟨n,by linarith only [h]⟩
  have hsum : Tendsto (fun n => part n l) atTop (𝓝 (Z l)) :=
    (summable_term hl).hasSum.tendsto_sum_nat
  have hlog := (Real.continuousAt_log (Z_pos hl).ne').tendsto.comp hsum
  have hlt : envelope t - ε - l*t < Real.log (Z l) := by
    linarith only [envelope_le ht hl,hε]
  obtain ⟨n,hn⟩ := ((tendsto_add_atTop_nat 1).eventually
    (hlog.eventually (lt_mem_nhds hlt))).exists
  change envelope t - ε - l*t < Real.log (part (n+1) l) at hn
  exact ⟨n,by linarith only [hn]⟩

/-- Compactness makes the truncation error uniform even across the critical
slope 1, without solving for the optimal infinite-volume parameter. -/
theorem uniform_partition {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (L : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ l ∈ Set.Icc (0 : ℝ) L,
      envelope t - ε < l*t + Real.log (part n l) := by
  let U := fun k : ℕ => {l : ℝ | envelope t - ε < l*t + Real.log (part (k+1) l)}
  have hop (k) : IsOpen (U k) := isOpen_lt continuous_const
    ((continuous_id.mul continuous_const).add
      ((part_continuous _).log (fun l => (part_pos (Nat.succ_pos k) l).ne')))
  have hcov : Set.Icc (0 : ℝ) L ⊆ ⋃ k, U k :=
    fun l _ => Set.mem_iUnion.mpr (partition_limit (l := l) ht hε)
  have hmon : Monotone U := by
    intro i j hij l hl
    exact lt_of_lt_of_le hl (add_le_add le_rfl (Real.log_le_log
      (part_pos (Nat.succ_pos i) l) (part_mono l (Nat.succ_le_succ hij))))
  obtain ⟨k,hk⟩ := isCompact_Icc.elim_directed_cover U hop hcov hmon.directed_le
  refine ⟨k+1,fun n hn l hl => ?_⟩
  exact lt_of_lt_of_le (hk hl) (add_le_add le_rfl
    (Real.log_le_log (part_pos (Nat.succ_pos k) l) (part_mono l hn)))

end HarmonicMenu
