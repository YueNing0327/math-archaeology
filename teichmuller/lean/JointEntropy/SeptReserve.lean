import JointEntropy.SeptTariff
import JointEntropy.MidFirstSlope

/-! seven-rebate.md (2). Use the very slope m attaining the negative
price. At active arguments it leaves at least 1.16 m² of rebate,
including when the slope cap binds. A square bound for the resulting
concave quadratic replaces the 140 interval tests in the manuscript. -/
open Set
namespace JointEntropy.Sept

variable {β ξ m q : ℝ}

/-- With w = (1-β)/(6β), use the square (m-w)². The logarithm is
bounded by its Padé lower bound; the remaining quartic has nonnegative
Bernstein coefficients on both pieces. -/
private theorem rebate_poly (ha : 0.25 ≤ β) (hb : β ≤ 1) :
    let w := (1/6)*(1-β)/β
    let L := 2*(1-β)/(1+β)
    (1+w-2.32*w)*(L+w-0.284) + 3.32*1.16*w^2 ≤ 3.32*(β-1+L) := by
  have hβ : 0 < β := by linarith only [ha]
  dsimp only
  field_simp
  rcases le_total β 0.58 with h | h
  · have hx := sub_nonneg.mpr ha
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 4, pow_nonneg hy 4, mul_nonneg hx (pow_nonneg hy 3),
      mul_nonneg hy (pow_nonneg hx 3), mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 2)]
  · have hx := sub_nonneg.mpr h
    have hy := sub_nonneg.mpr hb
    linarith only [pow_nonneg hx 4, pow_nonneg hy 4, mul_nonneg hx (pow_nonneg hy 3),
      mul_nonneg hy (pow_nonneg hx 3), mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 2)]

/-- Upper bound the concave quadratic in the slope by its tangent at c.
The sign checks allow a lower bound L on -log β and an upper bound w
on the displacement to be substituted simultaneously. -/
private theorem rebate_tangent {w c L : ℝ} (hw : ξ ≤ w) (hL : L ≤ -Real.log β)
    (ha : 0 ≤ 1+w-2.32*c) (hb : 1+w-2.32*c ≤ 3.32)
    (hm : 0 ≤ m) (hr : 3.32*m ≤ -Real.log β + ξ - 0.284)
    (hp : (1+w-2.32*c)*(L+w-0.284) + 3.32*1.16*c^2 ≤ 3.32*(β-1+L)) :
    (1+ξ)*m ≤ β-1-Real.log β + 1.16*m^2 := by
  have h := mul_le_mul_of_nonneg_left (hr.trans (sub_le_sub (add_le_add le_rfl hw) le_rfl)) ha
  linarith only [hp, h, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hL),
    sq_nonneg (m-c), mul_le_mul_of_nonneg_right hw hm]

private theorem rebate_active (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β)))
    (hm : 0 ≤ m) (hr : 3.32*m ≤ -Real.log β + ξ - 0.284) :
    (1+ξ)*m ≤ β-1-Real.log β + 1.16*m^2 := by
  rcases le_total β 0.25 with h | h
  · have hw : ξ ≤ 0.7 := (hξ.2.trans (min_le_left _ _)).trans
      (by linarith only [Real.log_two_lt_d9])
    have hL : 2.38-4*β ≤ -Real.log β := by
      have ht := Real.log_le_sub_one_of_pos (mul_pos
        (show (0:ℝ) < 2^2 by norm_num) hβ.1)
      rw [Real.log_mul (by norm_num) hβ.1.ne', Real.log_pow, Nat.cast_ofNat] at ht
      linarith only [ht, Real.log_two_gt_d9]
    exact rebate_tangent (c := 0.5) hw hL (by norm_num) (by norm_num) hm hr
      (by linarith only [h])
  have hw := hξ.2.trans (min_le_right _ _)
  have hw' : (1/6)*(1-β)/β ≤ 1/2 :=
    (div_le_iff₀ hβ.1).mpr (by linarith only [h])
  have hL : 2*(1-β)/(1+β) ≤ -Real.log β :=
    (div_le_iff₀ (add_pos zero_lt_one hβ.1)).mpr
      ((mid_log_lower hβ).trans_eq (mul_comm _ _))
  exact rebate_tangent (c := (1/6)*(1-β)/β) hw hL (by linarith only [hw'])
    (by linarith only [hw, hξ.1]) hm hr (rebate_poly h hβ.2)

theorem reserve (hq : admissible q) : Low.Reserve (tariff hq) := by
  intro β ξ hβ hξ
  let t := -Real.log β + ξ
  change (1+ξ)*rate q t ≤ β-1-Real.log β + max 0 (B q t - (rate q t)^2/2)
  have hq₀ : 0 ≤ q := by linarith only [hq.1]
  rcases le_total t (T q) with h | h
  · have hz : rate q t = 0 := by
      rw [rate, negativeSlope, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num)), min_eq_right hq₀]
    rw [hz, mul_zero]
    exact add_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hβ.1)) (le_max_left _ _)
  have hm : 0 ≤ rate q t := (negativeSlope_mem hq₀ (T q) 3.32 t).1
  have hr : 3.32*rate q t ≤ t-T q := by
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 3.32), rate, negativeSlope,
      max_eq_left (div_nonneg (sub_nonneg.mpr h) (by norm_num))]
    exact min_le_right _ _
  have hs : 3.32*rate q t ≤ t-0.284 :=
    hr.trans (sub_le_sub le_rfl (by linarith only [(T_bounds hq).1]))
  refine (rebate_active hβ hξ hm hs).trans (add_le_add le_rfl (le_max_of_le_right ?_))
  change 1.16*(rate q t)^2 ≤ rate q t*(t-T q) - 3.32*(rate q t)^2/2 - (rate q t)^2/2
  linarith only [mul_le_mul_of_nonneg_left hr hm]

end JointEntropy.Sept
