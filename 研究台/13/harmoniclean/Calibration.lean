/-
SPDX-License-Identifier: Apache-2.0
Tune the finite Gibbs family to an exact fractional budget via continuity.
No uniqueness or monotonicity of the inverse parameter is assumed.
-/
import RankMoments

open Finset RankRead RankRead.Law
noncomputable section
namespace HarmonicMenu

def budget (n : ℕ) (l : ℝ) := ∑ k, raw n (finiteWeight n l) k * price k

variable {n : ℕ} [NeZero n]

theorem budget_continuous (n : ℕ) [NeZero n] : Continuous (budget n) :=
  continuous_finsetSum _ fun k _ => (raw_continuous k).mul continuous_const

theorem budget_eq {l : ℝ} (hl : 0 ≤ l) :
    (family (sizes n hl)).F = budget n l := family_F _

theorem part_zero (n : ℕ) : part n 0 = n := by simp [part,term]

theorem budget_zero : budget n 0 = Real.log n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (npos n).ne'
  have hgap (i k : ℕ) : gap (finiteWeight n 0) (k+1) i = 0 := by
    induction k generalizing i with
    | zero => simp [gap,finiteWeight,term]
    | succ k ih => rw [gap,ih,ih,sub_self]
  rw [budget,sum_eq_single (0 : Fin n)]
  · simp only [raw, Fin.val_zero, Nat.choose_one_right, gap, finiteWeight,
      term, neg_zero, zero_mul, Real.exp_zero, mul_one, part_zero, mul_inv_cancel₀ hn,
      one_mul, price, Nat.cast_zero, zero_add, div_one]
  · intro k _ hk
    have hpos : k.val ≠ 0 := Fin.val_ne_of_ne hk
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [raw,hj,hgap, mul_zero,zero_mul]
  · simp

theorem entropy_cap (p : Law (Fin n)) : p.H ≤ Real.log n := by
  simpa only [zero_mul,zero_add,part_zero] using gibbs p 0

theorem slope_cap (l : ℝ) : l * average (thermal n l) ≤ (thermal n l).H := by
  rw [thermal_entropy]
  exact le_add_of_nonneg_right (Real.log_nonneg (part_one (npos n) l))

theorem budget_small (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 < t) :
    ∃ l : ℝ, 0 ≤ l ∧ budget n l < t := by
  have hs : ∃ s : ℝ, 1 < s ∧ Real.log (Z s) < t/2 := by
    by_contra! hs
    have hh := lower_envelope (t := 0) (x := t/2) (fun l hl => by simpa using hs l hl)
    rw [envelope_zero] at hh
    linarith only [hh,ht]
  obtain ⟨s,hs,hlog⟩ := hs
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast npos n)
  let K := 2*Real.log n / t + 1
  have hk : 0 < K := by unfold K; positivity
  have hK : Real.log n < K*(t/2) := by
    unfold K
    rw [add_mul,div_mul_eq_mul_div]
    field_simp
    linarith only [ht]
  let l := s*K
  have hpos : 0 ≤ l := mul_nonneg (zero_le_one.trans hs.le) hk.le
  let p := thermal n l
  have hcost : s * average p < t / 2 := by
    apply (mul_lt_mul_iff_right₀ hk).mp
    rw [← mul_assoc,mul_comm K]
    exact (slope_cap l).trans_lt ((entropy_cap p).trans_lt hK)
  refine ⟨l,hpos,?_⟩
  rw [← budget_eq hpos]
  have hm := (family (sizes n hpos)).F_le_M (family_pos _)
  rw [family_M,profile_sizes] at hm
  have hr := (Real.log_le_log (part_pos (npos n) s) (part_le_Z n hs)).trans_lt hlog
  exact hm.trans_lt ((gibbs p s).trans_lt (by linarith only [hcost,hr]))

/-- Every budget in (0, log n] occurs at a nonnegative finite slope. -/
theorem calibrate {t : ℝ} (ht : 0 < t) (hn : t ≤ Real.log n) :
    ∃ l : ℝ, 0 ≤ l ∧ budget n l = t := by
  obtain ⟨r,hr,ht'⟩ := budget_small n ht
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc' hr (budget_continuous n).continuousOn
    (show t ∈ Set.Icc (budget n r) (budget n 0) from ⟨ht'.le,by rw [budget_zero]; exact hn⟩)
  exact ⟨l,hl.1,he⟩

end HarmonicMenu
