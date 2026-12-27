import JointEntropy.PentNormalRateCash
import JointEntropy.PentNormalRateRadical
import JointEntropy.PentWallOutside

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
theorem lift_short (hr : 0 < r) (h : r ≤ 1) : lift 1 r = 2*(√(1/r)-1) + log r := by
  have he : 1 ≤ √(1/r) := Real.one_le_sqrt.mpr ((one_le_div hr).mpr h)
  rw [lift,max_eq_right he,ξ,Real.log_sqrt (by positivity),one_div,log_inv]; ring

theorem small_margin (_hp : p ∈ Ioc (1:ℝ) 9.411) (hL : 0 < L) (hl : L ≤ 1)
    (hr : r ∈ Ioc (0:ℝ) L) :
    liquid p false L r + lift 1 r - lift 1 L =
      2*√(1/L)*(√(1/(r/L))-1) - unitFee p (r/L) := by
  have h₀ := hr.1
  have he : √(1/L) * √(1/(r/L)) = √(1/r) := by
    rw [← Real.sqrt_mul (by positivity),show 1/L * (1/(r/L)) = 1/r by field_simp]
  rw [liquid_eq hL hr.1,cash,lift_short h₀ (hr.2.trans hl),lift_short hL hl,log_div h₀.ne' hL.ne']
  linarith only [he]

theorem margin_short (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : 0 < L) (hl : L ≤ 0.73)
    (hr : r ∈ Ioc (0:ℝ) L) :
    0.6*(lift 1 r-lift 1 L+log (L/r)) ≤ liquid p false L r + lift 1 r - lift 1 L := by
  have ht : r/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr.1 hL,(div_le_one hL).mpr hr.2⟩
  have hroot : 1.17 ≤ √(1/L) := by
    apply Real.le_sqrt_of_sq_le; rw [le_div_iff₀ hL]; linarith
  have h₁ : 1 ≤ √(1/(r/L)) := Real.one_le_sqrt.mpr ((one_le_div ht.1).mpr ht.2)
  have h := small_margin hp hL (by linarith) hr
  rw [liquid_eq hL hr.1,cash,log_div hr.1.ne' hL.ne'] at h ⊢
  rw [log_div hL.ne' hr.1.ne']
  linarith only [h,unit_bound hp ht,mul_le_mul_of_nonneg_right hroot (sub_nonneg.mpr h₁)]

theorem lift_cash (hr : 0 < r) (hle : r ≤ 1) : 0.6*log (1/r) ≤ 0.31 + lift 1 r := by
  have hu : 0 < √(1/r) := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < √(1/r)/1.6 by positivity)
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.6^3/2^2)
  rw [Real.log_div (by norm_num) (by norm_num),log_pow,log_pow] at hi
  rw [Real.log_div hu.ne' (by norm_num),log_sqrt (by positivity),one_div,log_inv] at h
  rw [lift_short hr hle,one_div,log_inv]
  norm_num at hi h ⊢
  linarith only [hi,h,Real.log_two_lt_d9]

theorem margin_log (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : 0 < L) (hr : r ∈ Ioc (0:ℝ) L)
    (hr₁ : r ≤ 1) : 0.6*log (min 1 L/r) ≤ liquid p false L r + lift 1 r - lift 1 L := by
  have ht : r/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr.1 hL,(div_le_one hL).mpr hr.2⟩
  have h₀ := hr.1
  have hbase : 0.6*log (1/(r/L)) ≤ cash p (r/L) + lift 1 (r/L) := by
    rcases le_total (r/L) 0.5 with h|h
    · exact (lift_cash ht.1 ht.2).trans (add_le_add (low_cash hp ⟨ht.1,h⟩) le_rfl)
    have he := log_le_sub_one_of_pos (Real.sqrt_pos.mpr (one_div_pos.mpr ht.1))
    rw [log_sqrt (one_div_nonneg.mpr ht.1.le),one_div,log_inv] at he
    rw [cash,lift_short ht.1 ht.2,one_div,log_inv]
    linarith only [he,show unitFee p (r/L) ≤ 0.8*(√((r/L)⁻¹)-1) by simpa only [one_div] using unit_half hp ⟨h,ht.2⟩]
  rcases le_total L 1 with h|h
  · rw [min_eq_right h,small_margin hp hL h hr]
    rw [cash,lift_short ht.1 ht.2,one_div,inv_div] at hbase
    have ha := Real.one_le_sqrt.mpr ((one_le_div hL).mpr h)
    have hb := Real.one_le_sqrt.mpr ((one_le_div ht.1).mpr ht.2)
    simp only [one_div,inv_div] at *
    linarith only [hbase,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hb)]
  rw [min_eq_left h,liquid_eq hL h₀,show lift 1 L = 0 by
    rw [lift,max_eq_left (Real.sqrt_le_one.mpr ((div_le_one hL).mpr h))]; simp [ξ],sub_zero]
  by_cases hs : r/L ≤ 0.5
  · exact (lift_cash h₀ hr₁).trans (add_le_add (low_cash hp ⟨ht.1,hs⟩) le_rfl)
  have hr₂ := div_le_self h₀.le h
  rw [lift_short ht.1 ht.2,one_div,log_inv] at hbase
  rw [lift_short h₀ hr₁,one_div,log_inv]
  have h₁ : 0 < r/L := ht.1
  have he : √(r/L)⁻¹ ≤ 1.6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    rw [← one_div,div_le_iff₀ h₁]; linarith⟩
  have hl := log_le_sub_one_of_pos (show 0 < √r⁻¹ / √(r/L)⁻¹ by positivity)
  rw [log_div (by positivity) (by positivity),log_sqrt (by positivity),
    log_sqrt (by positivity),log_inv,log_inv,div_sub_one (by positivity : √(r/L)⁻¹ ≠ 0)] at hl
  have hh := (le_div_iff₀ (by positivity : 0 < √(r/L)⁻¹)).mp hl
  linarith only [hh,hbase,mul_le_mul_of_nonpos_left he
    (show -log r/2 - -log (r/L)/2 ≤ 0 from by linarith only [log_le_log ht.1 hr₂])]

end JointEntropy.Grid.PentProjection
