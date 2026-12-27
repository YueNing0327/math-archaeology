import JointEntropy.PentExteriorRow

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross Quart
variable {m : ℕ} {p x t s L Z : ℝ}

/-- Convert a physical window into the actual row account without
rounding its left endpoint to the grid. -/
theorem row_payment {I : Rows m} {i : Fin m} {z : ℝ} (hx : 0 < x)
    (hi : i ∈ deck I) (hz : z ∈ segment i) :
    0.36 * (rank (deck I) i - frac (deck I)) *
      (1 + ∫ y in strip (I i), rate (max (frac (deck I)) z) y) ≤ x * outsideAt false x I i := by
  let L := frac (deck I)
  let h := rank (deck I) i - L
  have hL : 0 < L := by simpa [L,nlen] using (nlen_pos (x := 1) zero_lt_one hi)
  have hh : 0 ≤ h := sub_nonneg.mpr (rank_ge _ _)
  have hl : h ≤ z := by
    have hf := measure_ne_top_of_subset (strip_sub (deck I)) (measure_Ioo_lt_top (μ := volume)).ne
    have ht := measureReal_mono (inter_subset_left (t := Ioi z)) hf
    rw [strip_volume] at ht
    unfold h L
    rw [rank_eq hi hz]
    linarith only [ht]
  have hq := row_window (hL.trans_le (le_max_left L z)) (hL.trans_le (le_max_left L h))
    (max_le_max le_rfl hl) (I i)
  have hd : gapLen x I i = h/x := by rw [gapLen,nlen,← sub_div]
  have he : outsideAt false x I i = 0.36*(h/x) *
      (1 + quote (decide (bad (I i))) (frac (I i)) (max L h)) := by
    rw [outsideAt,ite_eq_left hi,outside,hd]
    simp only [Bool.false_eq_true,ite_false,nlen,quote,L,max_div_div_right hx.le,
      div_div_div_cancel_right₀ hx.ne',div_le_div_iff_of_pos_right hx]
  rw [he,← mul_assoc x,show x*(0.36*(h/x)) = 0.36*h by field_simp]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hq 1) (mul_nonneg (by norm_num) hh)

end JointEntropy.Grid.PentExterior
