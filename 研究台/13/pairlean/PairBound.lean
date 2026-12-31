/-
SPDX-License-Identifier: Apache-2.0
From a budget on total occupied values to ordered pair defects.
-/
import PairMoment

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype I]
variable (T : I → U → A)

/-- Uniform expectation over ordered pairs of distinct column indices. -/
def meanDefect : ℝ := pairTotal T / (count I * (count I - 1))

/-- A real-valued alphabet budget r suffices. Only the average number of occupied
    values is constrained, not the number of values in each column. -/
def Budget (r : ℝ) : Prop := supportTotal T ≤ count I * r

theorem alphabet_budget [Fintype A] : Budget T (count A) := by
  have h := sum_le_card_nsmul univ (fun i => occupied (T i)) (count A)
    (fun i _ => occupied_le_symbols _)
  rw [card_univ,nsmul_eq_mul] at h
  exact h

theorem budget_diagonal {r : ℝ} (budget : Budget T r) :
    count I * (count U - r) ≤ diagonal T := by
  rw [diagonal_eq,mul_sub]
  exact sub_le_sub_left budget _

/-- Nonnegative terms suppressed by the uniform budget bound. -/
theorem corrected {r : ℝ} (hr : 0 < r) (hm : 1 < count U)
    (small : r ≤ count U) (budget : Budget T r) :
    (√(count U / r) * diagonal T + remainder T (√(count U / r)))^2 ≤
      count U * (count U - 1) * (pairTotal T + diagonal T) := by
  have pos := zero_lt_one.trans hm
  let c := √(count U / r)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos pos hr)
  have cc : c^2 = count U / r := Real.sq_sqrt (div_pos pos hr).le
  have h : 1 ≤ c^2 := cc.symm ▸ (one_le_div hr).mpr small
  have sl : 0 ≤ slope c := div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h)) (by norm_num)
  have val : count U * (c^2)⁻¹ = r := by rw [cc]; field_simp
  have estimate := moment T hm.le hc
  rw [val] at estimate
  have step := mul_nonneg sl (sub_nonneg.mpr (show supportTotal T ≤ count I * r from budget))
  have base := mul_nonneg hc.le (diagonal_nonneg T)
  refine le_trans (pow_le_pow_left₀ (add_nonneg base (remainder_nonneg T hc.le)) ?_ 2) estimate
  exact add_le_add_left (le_add_of_nonneg_right step) _

/-- With replacement: S² ≤ r(m−1)(B+S), where S is the total single-column
    deficit and B is the total over *different* column indices. -/
theorem with_replacement {r : ℝ} (hr : 0 < r) (hm : 1 < count U)
    (small : r ≤ count U) (budget : Budget T r) :
    (diagonal T)^2 ≤ r * (count U - 1) * (pairTotal T + diagonal T) := by
  have pos := zero_lt_one.trans hm
  have est := corrected T hr hm small budget
  have n := Real.sqrt_nonneg (count U / r)
  have d := (pow_le_pow_left₀ (mul_nonneg n (diagonal_nonneg T))
    (le_add_of_nonneg_right (remainder_nonneg T n)) 2).trans est
  rw [mul_pow,Real.sq_sqrt (div_pos pos hr).le,div_mul_eq_mul_div,
    div_le_iff₀ hr] at d
  apply (mul_le_mul_iff_right₀ pos).mp
  exact d.trans_eq (by ring)

/-- The positive part is essential: below the threshold the quadratic
    alone need not increase as the diagonal mass increases. -/
lemma positive_part {s d q b x : ℝ} (hs : 1 < s) (hd : 0 ≤ d) (hq : 0 < q)
    (hb : 0 ≤ b) (hx : s*d ≤ x) (bound : x^2 ≤ q * (b+x)) :
    max 0 (s*d^2/q - d) / (s-1) ≤ b / (s*(s-1)) := by
  have ps := zero_lt_one.trans hs
  have h : (s*d)^2 ≤ q * (b+s*d) := by
    rcases le_total (s*d) q with e|e
    · rw [sq]
      exact mul_le_mul e (le_add_of_nonneg_left hb) (mul_nonneg ps.le hd) hq.le
    · have z := mul_nonneg (sub_nonneg.mpr hx)
        (add_nonneg (mul_nonneg ps.le hd) (sub_nonneg.mpr (e.trans hx)))
      linarith only [z,bound]
  have y : s*d^2/q - d ≤ b/s := by
    rw [le_div_iff₀ ps,sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ hq]
    linarith only [h]
  rw [← div_div]
  exact div_le_div_of_nonneg_right (max_le (div_nonneg hb ps.le) y) (sub_nonneg.mpr hs.le)

/-- General bound for arbitrary symbol types, with only an average support budget. -/
theorem budget_bound {r : ℝ} (hs : 1 < count I) (hr : 0 < r) (hm : 1 < count U)
    (small : r ≤ count U) (budget : Budget T r) :
    max 0 (count I * (count U - r)^2 / (r * (count U - 1)) - (count U - r))
      / (count I - 1) ≤ meanDefect T :=
  positive_part hs (sub_nonneg.mpr small) (mul_pos hr (sub_pos.mpr hm))
    (pairTotal_nonneg T) (budget_diagonal T budget) (with_replacement T hr hm small budget)

/-- Uniform r-symbol table. No assumption on row repetitions, absent symbols,
    equality of column histograms, or pairwise independence. -/
theorem pair_bound [Fintype A] (hs : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A)
    (hm : Fintype.card A ≤ Fintype.card U) :
    max 0 (count I * (count U - count A)^2 / (count A * (count U - 1))
      - (count U - count A)) / (count I - 1) ≤ meanDefect T := by
  have hs' : 1 < count I := Nat.one_lt_cast.mpr hs
  have hr' : 1 < count A := Nat.one_lt_cast.mpr hr
  have hm' : count A ≤ count U := Nat.cast_le.mpr hm
  exact budget_bound T hs' (zero_lt_one.trans hr') (hr'.trans_le hm') hm' (alphabet_budget T)

end PairDefect
