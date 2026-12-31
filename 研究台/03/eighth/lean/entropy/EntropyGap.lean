/-
SPDX-License-Identifier: Apache-2.0
A binary entropy cap from the MolsTen Gibbs certificate. Work with
unnormalized cell masses; division occurs only in the final rate theorem.
-/
import Conjectures.MolsTen.GibbsRelativeEntropyNonnegative

open Finset Real
noncomputable section
namespace EntropyGap

def xlog (x : ℝ) := x * Real.log x
def load (x y : ℝ) := xlog (x+y) - xlog x - xlog y
def residual (x y : ℝ) := load x y - Real.log 4 * min x y

theorem log_cap_pos : 0 < Real.log (5/4) := Real.log_pos (by norm_num)

/-- The positive case comes directly from the original desk proof, with
the comparison distribution (4/5, 1/5). -/
theorem positive_cap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    load x y ≤ (x+y) * Real.log (5/4) + Real.log 4 * y := by
  let p : Fin 2 → ℝ := ![x/(x+y), y/(x+y)]
  let q : Fin 2 → ℝ := ![4/5, 1/5]
  have hsum : 0 < x+y := add_pos hx hy
  have hp : ∀ i, 0 < p i := by
    intro i
    fin_cases i
    · exact div_pos hx hsum
    · exact div_pos hy hsum
  have hq : ∀ i, 0 < q i := by
    intro i
    fin_cases i <;> norm_num [q]
  have hp₁ : ∑ i, p i = 1 := by
    rw [Fin.sum_univ_two]
    exact (add_div x y (x+y)).symm.trans (div_self hsum.ne')
  have hq₁ : ∑ i, q i = 1 := by norm_num [Fin.sum_univ_two, q]
  have g := Conjectures.MolsTen.GibbsRelativeEntropyNonnegative (Fin 2) p q hp hq hp₁ hq₁
  have l₁ : Real.log (4/5) = -Real.log (5/4) := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
    ring
  have l₂ : Real.log (1/5) = -Real.log (5/4) - Real.log 4 := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  rw [Fin.sum_univ_two,Real.log_div (hp 0).ne' (hq 0).ne',
    Real.log_div (hp 1).ne' (hq 1).ne'] at g
  simp only [p,q,Matrix.cons_val_zero,Matrix.cons_val_one,l₁,l₂,
    Real.log_div hx.ne' hsum.ne',Real.log_div hy.ne' hsum.ne'] at g
  have r := mul_nonneg hsum.le g
  rw [mul_add, ← mul_assoc, ← mul_assoc (x+y),mul_div_cancel₀ _ hsum.ne',
    mul_div_cancel₀ _ hsum.ne'] at r
  unfold load xlog
  linarith only [r]

/-- The other inequality uses 4xy ≤ (x+y)^2, including ties. -/
theorem positive_floor {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    Real.log 4 * y ≤ load x y := by
  have hx : 0 < x := hy.trans_le h
  have hs : 0 < x+y := add_pos hx hy
  have gm : 4*x*y ≤ (x+y)^2 := by nlinarith only [sq_nonneg (x-y)]
  have k := Real.log_le_log (by positivity) gm
  rw [Real.log_mul (by positivity) hy.ne',Real.log_mul (by norm_num) hx.ne',
    Real.log_pow] at k
  push_cast at k
  have g := Real.log_le_log hx (le_add_of_nonneg_right hy.le)
  unfold load xlog
  linarith only [mul_le_mul_of_nonneg_right k hy.le,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

theorem ordered_bounds {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    0 ≤ residual x y ∧ residual x y ≤ (x+y) * Real.log (5/4) := by
  rw [residual,min_eq_right h]
  rcases hy.eq_or_lt with hz|hp
  · subst y
    simpa [load,xlog] using mul_nonneg h log_cap_pos.le
  · exact ⟨sub_nonneg.mpr (positive_floor hp h),
      sub_le_iff_le_add.mpr (positive_cap (hp.trans_le h) hp)⟩

theorem row_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ residual x y ∧ residual x y ≤ (x+y) * Real.log (5/4) := by
  rcases le_total y x with h|h
  · exact ordered_bounds hy h
  · have e : residual x y = residual y x := by
      unfold residual load
      rw [min_comm, add_comm x y]
      ring
    rw [e,add_comm x y]
    exact ordered_bounds hx h

variable {ι : Type*} [Fintype ι]

abbrev Table (ι : Type*) := ι → Bool → ℝ
def hits (A : Table ι) := ∑ i, max (A i false) (A i true)
def total (A : Table ι) := ∑ i, (A i false + A i true)
def logLoad (A : Table ι) := ∑ i, (xlog (A i false) + xlog (A i true))
def entropy (A : Table ι) := Real.log (total A) - logLoad A / total A
def remainder (A : Table ι) := ∑ i, residual (A i false) (A i true)

theorem remainder_bounds {A : Table ι} (ha : ∀ i z, 0 ≤ A i z) :
    0 ≤ remainder A ∧ remainder A ≤ total A * Real.log (5/4) := by
  rw [remainder, total, sum_mul]
  exact ⟨sum_nonneg (fun i _ => (row_bounds (ha i false) (ha i true)).1),
    sum_le_sum (fun i _ => (row_bounds (ha i false) (ha i true)).2)⟩

theorem remainder_identity (A : Table ι) : remainder A =
    (∑ i, xlog (A i false + A i true)) - logLoad A -
     Real.log 4 * (total A - hits A) := by
  rw [remainder,logLoad,total,hits,← sum_sub_distrib,← sum_sub_distrib,
      mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  have eq := min_add_max (A i false) (A i true)
  unfold residual load
  linarith only [congrArg (fun z => Real.log 4 * z) eq]

/-- Same labelled row masses and same Shannon information suffice. No
assumption on the number of rows, other marginals or second moments. -/
theorem load_gap {A B : Table ι} (ha : ∀ i z, 0 ≤ A i z) (hb : ∀ i z, 0 ≤ B i z)
    (hr : ∀ i, A i false + A i true = B i false + B i true)
    (hc : logLoad A = logLoad B) :
    Real.log 4 * |hits A - hits B| ≤ total A * Real.log (5/4) := by
  have hm : total A = total B := sum_congr rfl (fun i _ => hr i)
  have q : remainder A - remainder B = Real.log 4 * (hits A - hits B) := by
    rw [remainder_identity, remainder_identity, hc, hm]
    simp only [hr]
    ring
  obtain ⟨u,v⟩ := remainder_bounds ha
  obtain ⟨w,z⟩ := remainder_bounds hb
  rw [← hm] at z
  rw [← abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)),← abs_mul,← q]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem entropy_bound {A B : Table ι} (ha : ∀ i z, 0 ≤ A i z) (hb : ∀ i z, 0 ≤ B i z)
    (hr : ∀ i, A i false + A i true = B i false + B i true)
    (hm : 0 < total A) (hc : entropy A = entropy B) :
    |hits A / total A - hits B / total B| ≤ Real.log (5/4) / Real.log 4 := by
  have htotal : total A = total B := sum_congr rfl (fun i _ => hr i)
  rw [entropy,entropy,← htotal] at hc
  have hload := (div_left_inj₀ hm.ne').mp (sub_right_inj.mp hc)
  rw [← htotal,← sub_div,abs_div,abs_of_pos hm,div_le_div_iff₀ hm (Real.log_pos (by norm_num))]
  rw [mul_comm, mul_comm (Real.log (5/4))]
  exact load_gap ha hb hr hload

end EntropyGap
