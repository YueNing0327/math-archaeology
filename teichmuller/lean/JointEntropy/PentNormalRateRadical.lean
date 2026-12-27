import JointEntropy.PentNormalRateCore
open Set Real
namespace JointEntropy.Grid.PentProjection
open JointEntropy.Cross
variable {p L t r b : ℝ}
private theorem small_rad (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 0.5) :
    0.36*ω p t*(√(1/t)+1) ≤ 0.936 := by
  have ht0 := ht.1
  rcases le_total t 0.02 with h|h
  · have ht' : t*√(1/t) ≤ 0.15 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,sq_sqrt (by positivity),sq t,mul_assoc,mul_div_cancel₀ _ ht0.ne']
      linarith only [h]
    have hu := (basic_rate hp ⟨ht0,by linarith only [h]⟩).2
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ √(1/t)+1),h,ht']
  have hb := (rate_box t ⟨h,ht.2⟩).2
  have hh := half_rate hp ht
  have hq : halfRate t*√(1/t) ≤ 0.936-halfRate t := by
    apply le_of_sq_le_sq _ (by linarith only [hh.2])
    rw [mul_pow,sq_sqrt (by positivity),← mul_div_assoc,mul_one,div_le_iff₀ ht0,sq,sq]
    exact hb
  linarith only [hh.1,hq,mul_le_mul_of_nonneg_right hh.1 (sqrt_nonneg (1/t))]

private theorem big_rad (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Icc (0.5:ℝ) 1) :
    0.36*ω p t*(√(1/t)+1) ≤ 0.8 := by
  have ht0 : 0 < t := by linarith only [ht.1]
  have hu : √(1/t) ≤ 1.42 := by
    rw [sqrt_le_iff];exact ⟨by norm_num,(div_le_iff₀ ht0).mpr (by linarith only [ht.1])⟩
  have hb := (basic_rate hp ⟨ht0,ht.2⟩).1
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ √(1/t)+1),hu]

private theorem rad_convert (ht : t ∈ Ioc (0:ℝ) 1) {a : ℝ}
    (h : 0.36*ω p t*(√(1/t)+1) ≤ a) : unitFee p t ≤ a*(√(1/t)-1) := by
  have ht0 := ht.1
  have ht1 : 1 ≤ √(1/t) := (le_sqrt' zero_lt_one).mpr (by rw [one_pow];exact (one_le_div ht0).mpr ht.2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht1))
  rw [mul_assoc _ (_+1),← sq_sub_sq,sq_sqrt (by positivity)]
  unfold unitFee;field_simp

theorem unit_bound (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 1) :
    unitFee p t ≤ 0.936*(√(1/t)-1) := by
  apply rad_convert ht
  rcases le_total t 0.5 with h|h
  · exact small_rad hp ⟨ht.1,h⟩
  · linarith only [big_rad hp ⟨h,ht.2⟩]

theorem unit_half (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Icc (0.5:ℝ) 1) :
    unitFee p t ≤ 0.8*(√(1/t)-1) :=
  rad_convert ⟨by linarith only [ht.1],ht.2⟩ (big_rad hp ht)

end JointEntropy.Grid.PentProjection
