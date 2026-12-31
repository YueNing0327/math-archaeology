/-
SPDX-License-Identifier: Apache-2.0
Countable entropy, the exact Gibbs gap, and its unique zero.
-/
import Envelope
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Finset Filter
noncomputable section
namespace HarmonicMenu

def W (l : ℝ) (i : ℕ) := (Z l)⁻¹ * term l i

def entropyCell (x : ℝ) := -(x * Real.log x)
def entropy (v : ℕ → ℝ) := ∑' i, entropyCell (v i)

theorem W_pos {l : ℝ} (hl : 1 < l) (i : ℕ) : 0 < W l i :=
  mul_pos (inv_pos.mpr (Z_pos hl)) (term_pos _ _)

theorem W_sum {l : ℝ} (hl : 1 < l) : HasSum (W l) 1 := by
  have h := (summable_term hl).hasSum.mul_left (Z l)⁻¹
  exact (inv_mul_cancel₀ (Z_pos hl).ne' : (Z l)⁻¹ * Z l = 1) ▸
    (show HasSum (W l) ((Z l)⁻¹ * Z l) from h)

theorem log_W {l : ℝ} (hl : 1 < l) (i : ℕ) :
    Real.log (W l i) = -l*h i - Real.log (Z l) := by
  rw [W,Real.log_mul (inv_ne_zero (Z_pos hl).ne') (term_pos _ _).ne',
    Real.log_inv,term,Real.log_exp]
  ring

theorem cell_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x/y) + y - x ∧
    (x * Real.log (x/y) + y - x = 0 ↔ x = y) := by
  by_cases he : x = y
  · simp [he,div_self hy.ne']
  have h : 0 < x * Real.log (x/y) + y - x := by
    rcases hx.eq_or_lt with h0|hp
    · simpa only [← h0,zero_mul,zero_add,sub_zero] using hy
    have hne : y/x ≠ 1 := fun hc => he ((div_eq_one_iff_eq hp.ne').mp hc).symm
    have hg := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hy hp) hne) hp
    rw [← inv_div, Real.log_inv, inv_div, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hg
    linarith only [hg]
  exact ⟨h.le,iff_of_false h.ne' he⟩

theorem cell_chain {l x : ℝ} (hl : 1 < l) (hx : 0 ≤ x) (i : ℕ) :
    x * Real.log (x / W l i) = l*(x*h i) + Real.log (Z l)*x - entropyCell x := by
  rcases hx.eq_or_lt with hz|hp
  · simp [← hz,entropyCell]
  rw [Real.log_div hp.ne' (W_pos hl i).ne',log_W hl,entropyCell]
  ring

/-- Finiteness follows from the harmonic moment; it is not assumed separately.
The second line identifies the entire gap as a convergent relative entropy. -/
theorem countable_gibbs {v : ℕ → ℝ} {t l : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hs : HasSum v 1) (ht : HasSum (fun i => v i*h i) t) (hl : 1 < l) :
    Summable (fun i => entropyCell (v i)) ∧
    HasSum (fun i => v i * Real.log (v i / W l i)) (l*t + Real.log (Z l) - entropy v) ∧
    entropy v ≤ l*t + Real.log (Z l) ∧
    (entropy v = l*t + Real.log (Z l) ↔ v = W l) := by
  have he := (ht.mul_left l).add (hs.mul_left (Real.log (Z l)))
  rw [mul_one] at he
  have upper := (he.add (W_sum hl)).sub hs
  have hH : Summable (fun i => entropyCell (v i)) := by
    apply upper.summable.of_nonneg_of_le
    · intro i
      have hle := (hs.summable.le_tsum i (fun j _ => hv j)).trans hs.tsum_eq.le
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hv i) (Real.log_nonpos (hv i) hle))
    · intro i
      have h := (cell_gap (hv i) (W_pos hl i)).1
      rw [cell_chain hl (hv i)] at h
      linarith only [h]
  have hd : HasSum (fun i => v i * Real.log (v i / W l i)) (l*t+Real.log (Z l)-entropy v) :=
    (he.sub hH.hasSum).congr_fun fun i => cell_chain hl (hv i) i
  have hd' := (hd.add (W_sum hl)).sub hs
  rw [add_sub_cancel_right] at hd'
  have hz (i) := (cell_gap (hv i) (W_pos hl i)).1
  refine ⟨hH,hd,sub_nonneg.mp (hd'.nonneg hz),?_⟩
  constructor
  · intro h
    funext i
    apply (cell_gap (hv i) (W_pos hl i)).2.mp
    refine le_antisymm ?_ (hz i)
    have hi := (hd'.summable.le_tsum i (fun j _ => hz j)).trans hd'.tsum_eq.le
    rwa [h,sub_self] at hi
  · intro h
    have hi : HasSum (fun i => v i * Real.log (v i / W l i)) 0 := by
      refine (hasSum_zero (β := ℕ)).congr_fun ?_
      intro i
      simp only [h,div_self (W_pos hl i).ne',Real.log_one,mul_zero]
    exact (sub_eq_zero.mp (hd.unique hi)).symm

end HarmonicMenu
