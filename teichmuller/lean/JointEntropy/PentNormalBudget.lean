import JointEntropy.PentNormalThird
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
theorem short_price (hL : L ∈ Ioc (0:ℝ) (4/9)) : 1 ≤ D₃ L := by
  have hl := hL.1
  rw [D₃]; split
  · rename_i h
    have ht : 2 ≤ (2/L)^(1/(3:ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      rw [cube (by positivity),le_div_iff₀ hl]; linarith only [h]
    linarith only [ht]
  · have ht : 1.5 ≤ √(1/L) := (le_sqrt' (by norm_num)).mpr
      ((le_div_iff₀ hl).mpr (by linarith only [hL.2]))
    linarith only [ht]

theorem long_price (hL : L ∈ Icc (4/9:ℝ) 1) :
    0 ≤ D₃ L ∧ D₃ L ≤ 1 ∧ slack L ≤ 1-D₃ L ∧ (3/4 < L → 0.65 ≤ 1-D₃ L) := by
  have hl : 0 < L := by linarith only [hL.1]
  rw [D₃,ite_eq_right (by linarith only [hL.1])]
  have ht : 1 ≤ √(1/L) := (le_sqrt' zero_lt_one).mpr (by rw [one_pow];exact (one_le_div hl).mpr hL.2)
  have ht' : √(1/L) ≤ 1.5 := by
    rw [sqrt_le_iff]; exact ⟨by norm_num,(div_le_iff₀ hl).mpr (by linarith only [hL.1])⟩
  have hb (h : 3/4 < L) : 0.65 ≤ 1-(2*√(1/L)-2) := by
    have h1 : √(1/L) ≤ 1.175 := by
      rw [sqrt_le_iff];exact ⟨by norm_num,(div_le_iff₀ hl).mpr (by linarith only [h])⟩
    linarith only [h1]
  refine ⟨by linarith only [ht],by linarith only [ht'],?_,hb⟩
  unfold slack;split_ifs with h h'
  · linarith only [ht']
  · have h1 : √(1/L) ≤ 1.45 := by
      rw [sqrt_le_iff];exact ⟨by norm_num,(div_le_iff₀ hl).mpr (by linarith only [h])⟩
    linarith only [h1]
  · linarith only [hb (not_le.mp h')]

private theorem gap (hL : L ∈ Icc (4/9:ℝ) 1) {r s : ℝ} (hs : 0 < s)
    (ht : s^2 ≤ L) (hr : r ≤ s^3*(s+2)) : r*(D₃ L)^2 ≤ 4*L*(L-(1-D₃ L)) := by
  have hl : 0 < L := by linarith only [hL.1]
  have h := (le_sqrt' hs).mpr ht
  have hu := hr.trans (mul_le_mul (pow_le_pow_left₀ hs.le h 3) (add_le_add_left h 2)
    (by positivity) (by positivity))
  rw [D₃,ite_eq_right (by linarith only [hL.1]),sqrt_div zero_le_one,sqrt_one]
  have he : 4*L*(L-(1-(2*(1/√L)-2))) = (√L)^3*(√L+2)*(2*(1/√L)-2)^2 := by
    have hh := sq_sqrt hl.le
    generalize √L = x at *
    have hx := hs.trans_le h
    rw [← hh];field_simp; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

theorem budget_mid (hL : L ∈ Icc (4/9:ℝ) 1) (B : ℝ) :
    L*(1-D₃ L)+B*(8/9*D₃ L) ≤ L^2+B^2 := by
  have h := gap (r := 64/81) (s := 2/3) hL (by norm_num) (by linarith only [hL.1]) (by norm_num)
  linarith only [h,sq_nonneg (B-4/9*D₃ L)]

theorem budget_long (hL : L ∈ Icc (3/4:ℝ) 1) {B : ℝ} (hb : 0 ≤ B) :
    L*(1-D₃ L)+B*D₃ L ≤ L^2+B^2 ∧
    (0.24*L ≤ B → L*(1-D₃ L)+B*(D₃ L+0.08) ≤ L^2+B^2) := by
  have h := gap (r := 1.8) (s := 0.86) (show L ∈ Icc (4/9:ℝ) 1 from ⟨by linarith only [hL.1],hL.2⟩)
    (by norm_num) (by linarith only [hL.1]) (by norm_num)
  constructor
  · linarith only [h,sq_nonneg (D₃ L),sq_nonneg (B-D₃ L/2)]
  intro ht
  linarith only [h,sq_nonneg (B-0.9*D₃ L),mul_nonneg hb
    (show 0 ≤ B-0.18 by linarith only [hL.1,ht])]

end JointEntropy.Grid.Pent
