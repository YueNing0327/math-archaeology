import JointEntropy.PentNormalGap
open Set Real MeasureTheory Teichmuller
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pent
open Quart Site Ramp
variable {m : ℕ} {p L : ℝ}
def reserve (L f : ℝ) := L^2+(2-3*L)*f-L*(f*D₂ f)
theorem reserve_bounds {f : ℝ} (hl : L ∈ Icc (0:ℝ) 1) (hf : f ∈ Ioc (0:ℝ) 1) :
    (max (f-L) 0)^2 ≤ reserve L f ∧ (1-L)*f ≤ L^2+reserve L f := by
  have hf0 := hf.1
  unfold reserve D₂;split
  · rename_i h
    let x := f*√(2/f)
    have hx : x^2 = 2*f := by
      unfold x;rw [mul_pow,sq_sqrt (by positivity)];field_simp
    have he : L^2+(2-3*L)*f-L*(f*(2*√(2/f)-3)) = (x-L)^2 := by
      rw [sub_sq,hx];unfold x;ring
    rw [he]
    constructor
    · by_cases hu : f ≤ L
      · rw [max_eq_right (sub_nonpos.mpr hu),zero_pow (by decide : 2 ≠ 0)];exact sq_nonneg _
      have ht : f ≤ x := by
        apply le_of_sq_le_sq _ (by unfold x;positivity)
        rw [hx];linarith only [mul_le_mul_of_nonneg_right h hf0.le,hf0]
      rw [max_eq_left (sub_nonneg.mpr (not_le.mp hu).le)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (not_le.mp hu).le) (sub_le_sub ht le_rfl) 2
    · linarith only [hx,sq_nonneg (x-2*L),mul_nonneg hl.1 hf0.le]
  · rename_i h
    rw [mul_sub f (1/f),mul_div_cancel₀ _ hf0.ne']
    constructor
    · by_cases hu : f ≤ L
      · rw [max_eq_right (sub_nonpos.mpr hu),zero_pow (by decide : 2 ≠ 0)]
        linarith only [mul_nonneg (sub_nonneg.mpr hl.2) (show 0 ≤ 2*f-L by linarith only [h,hl.2])]
      · rw [max_eq_left (sub_nonneg.mpr (not_le.mp hu).le)]
        linarith only [hu,mul_le_mul_of_nonneg_right hf.2 hf0.le]
    · linarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le (sub_nonneg.mpr hl.2),
        sq_nonneg (L-3/8)]

end JointEntropy.Grid.Pent
