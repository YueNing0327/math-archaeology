import JointEntropy.SeptDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! seven-next-small.md §2 (4). Instead of tangents to the whole drop,
take tangents to exp(-y) at log(8/5) and log(5/4). Each reduces the loss
to a cubic with rational coefficients. The final interpolation is in the
paired mass: the same y is used on both sides. -/

open Real
namespace JointEntropy.Sept
variable {y m v l : ℝ}

private theorem tangent {r a : ℝ} (hr : 0 < r) (ha : log r ≤ -a) (y : ℝ) :
    r*(1+a-y) ≤ exp (-y) := by
  have h := add_one_le_exp (-y-log r)
  rw [exp_sub, exp_log hr, le_div_iff₀ hr] at h
  linarith only [h, mul_le_mul_of_nonneg_left ha hr.le]

private noncomputable def cubic (y r : ℝ) :=
  1.86*0.776-y-r*(1+0.86*r)*(0.776-(y+1.86-(1+0.86*r))/3.32)

private theorem drop_cubic {r : ℝ} (hy : y ≤ 1) (hr : 0 ≤ r) (he : r ≤ exp (-y)) :
    drop y ≤ cubic y r := by
  have hv : 1+0.86*r ≤ V y := by unfold V; linarith only [he]
  have hn : 0 ≤ 1+0.86*r := by positivity
  have hb : 0 ≤ 0.776-(y+1.86-(1+0.86*r))/3.32 := by
    rw [sub_nonneg, div_le_iff₀ (by norm_num)]
    linarith only [hy, hr]
  have hb' : 0.776-(y+1.86-(1+0.86*r))/3.32 ≤
      max 0 (0.776-(y+1.86-V y)/3.32) :=
    le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (sub_le_sub_left hv _) (by norm_num)) _) (le_max_right _ _)
  exact sub_le_sub_left (mul_le_mul (mul_le_mul he hv hn (exp_pos _).le)
    hb' hb (mul_nonneg (exp_pos _).le (hn.trans hv))) _

private theorem drop_linear (y : ℝ) : drop y ≤ 1.86*0.776-y :=
  sub_le_self _ (mul_nonneg (mul_nonneg (exp_pos _).le (by unfold V; positivity))
    (le_max_left _ _))

/-- First nonzero endpoint: m = A₀*v. -/
theorem drop_knee (hy : 0 ≤ y) : A₀*drop y-y ≤ 3.334 := by
  have ha : 0 ≤ A₀ := by unfold A₀; linarith only [log_two_gt_d9]
  have ha' : A₀ ≤ 8.318 := by unfold A₀; linarith only [log_two_lt_d9]
  rcases le_total (drop y) 0 with hd|hd
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ha hd, hy]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right ha' hd) le_rfl) ?_
  rcases le_total 1 y with h | h
  · linarith only [drop_linear y, h]
  have hlog : log (5/8) ≤ -0.47 := by
    rw [log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith only [log_five_lt_d9, log_two_gt_d9]
  have hc := drop_cubic h (by linarith only [h]) (tangent (by norm_num) hlog y)
  unfold cubic at hc
  rw [div_eq_mul_inv _ 3.32, show (3.32:ℝ)⁻¹ = 25/83 by norm_num] at hc
  have hs := sq_nonneg (y-0.484)
  linarith only [hc, hs, mul_nonneg (sub_nonneg.mpr h) hs, hy, h]

/-- Half-deletion endpoint: m = v. -/
theorem drop_half (hy : 0 ≤ y) : drop y-y ≤ 0.112 := by
  rcases le_total 1 y with h | h
  · linarith only [drop_linear y, h]
  have hlog : log (4/5) ≤ -0.22314 := by
    rw [log_div (by norm_num) (by norm_num), log_four_eq]
    linarith only [log_five_gt_d9, log_two_lt_d9]
  have hc := drop_cubic h (by linarith only [h]) (tangent (by norm_num) hlog y)
  unfold cubic at hc
  rw [div_eq_mul_inv _ 3.32, show (3.32:ℝ)⁻¹ = 25/83 by norm_num] at hc
  have hs := sq_nonneg (y-0.199)
  linarith only [hc, hs, mul_nonneg (sub_nonneg.mpr h) hs, hy, h]

/-- The second affine bound interpolates the two estimates between
m = v and m = A₀*v. For smaller paired mass, use the half bound alone. -/
theorem move_le (hy : 0 ≤ y) (hv : 0 ≤ v) (hm : 0 ≤ m) (hl : m ≤ l-v)
    (hmv : m ≤ A₀*v) (hvl : v ≤ l/2) : m*drop y-v*y ≤ moveFee l v := by
  have ha : 0 < A₀-1 := by unfold A₀; linarith only [log_two_gt_d9]
  refine le_min ?_ ?_
  · rcases le_total (drop y) 0 with h|h
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hm h, mul_nonneg hv hy, hv]
    linarith only [mul_le_mul_of_nonneg_right hmv h, mul_le_mul_of_nonneg_left (drop_knee hy) hv]
  · rcases le_total m v with h|h
    · have hfee : 0 ≤ (3.334-0.112)/(A₀-1)*(l-2*v) :=
        mul_nonneg (div_nonneg (by norm_num) ha.le) (by linarith only [hvl])
      linarith only [mul_le_mul_of_nonneg_left (drop_half hy) hm,
        mul_le_mul_of_nonneg_right h hy, h, hfee]
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left (drop_knee hy) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (drop_half hy) (sub_nonneg.mpr hmv), hl]

end JointEntropy.Sept
