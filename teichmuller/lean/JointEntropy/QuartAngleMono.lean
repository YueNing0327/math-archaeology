import JointEntropy.QuartDefs

/-! The angular increment in binary-transfer/four.md §2.
In the coordinate t = √(2/x), the two branches form a convex quadratic
with its slope capped at two. Comparing its supporting lines avoids
differentiating through the switch at x = 1/2. -/

noncomputable section
namespace JointEntropy.Grid.Quart

private def cappedQuad (t : ℝ) : ℝ :=
  if 2 ≤ t then 2*t - 3 else t^2/2 - 1

private theorem D₂_capped {x : ℝ} (hx : 0 < x) :
    D₂ x = cappedQuad (Real.sqrt (2/x)) := by
  have hs : 2 ≤ Real.sqrt (2/x) ↔ x ≤ 1/2 := by
    rw [Real.le_sqrt' (by norm_num), le_div_iff₀ hx]
    constructor <;> intro h <;> linarith
  unfold D₂ cappedQuad
  simp only [hs, Real.sq_sqrt (show 0 ≤ 2/x by positivity)]
  split
  · rfl
  · ring

private theorem capped_support (t u : ℝ) :
    min t 2 * (u-t) ≤ cappedQuad u - cappedQuad t := by
  unfold cappedQuad
  by_cases ht : 2 ≤ t
  · rw [min_eq_right ht, ite_eq_left ht]
    split
    · linarith
    · linarith only [sq_nonneg (u-2)]
  · rw [min_eq_left (not_le.mp ht).le, ite_eq_right ht]
    split
    · rename_i hu
      linarith only [sq_nonneg (2-t),
        mul_nonneg (sub_nonneg.mpr (not_le.mp ht).le) (sub_nonneg.mpr hu)]
    · linarith only [sq_nonneg (u-t)]

/-- Moving two arguments farther apart increases their sum of costs,
even when the rightward move is larger than the leftward one. -/
private theorem capped_pair {x y z w : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hd : y-x ≤ w-z) :
    cappedQuad y + cappedQuad z ≤ cappedQuad x + cappedQuad w := by
  have h := mul_le_mul (min_le_min_right (2:ℝ) hyz) hd
    (sub_nonneg.mpr hxy) (le_min (hx.trans (hxy.trans hyz)) (by norm_num))
  linarith only [h, capped_support y x, capped_support z w]

private theorem capped_diff {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : 0 < t) (ht' : t ≤ 1) :
    cappedQuad (x/t) - cappedQuad x ≤ cappedQuad (y/t) - cappedQuad y := by
  have hd : y-x ≤ y/t - x/t := by
    rw [← sub_div]
    exact le_div_self (sub_nonneg.mpr hxy) ht ht'
  rcases le_total y (x/t) with h | h
  · linarith only [capped_pair hx hxy h hd]
  · have h' : x/t - x ≤ y/t - y := by linarith only [hd]
    linarith only [capped_pair hx (le_div_self hx ht ht') h h']

theorem D₂_diff {L R q : ℝ} (hL : 0 < L) (hLR : L ≤ R) (hR : R ≤ 1)
    (hq : q ∈ Set.Ioc (0:ℝ) 1) :
    D₂ (R*q) - D₂ R ≤ D₂ (L*q) - D₂ L := by
  have hR0 := hL.trans_le hLR
  have hx : 1 ≤ Real.sqrt (2/R) := by
    rw [Real.le_sqrt' zero_lt_one, le_div_iff₀ hR0]
    linarith only [hR]
  rw [D₂_capped (mul_pos hR0 hq.1), D₂_capped hR0, D₂_capped (mul_pos hL hq.1),
    D₂_capped hL, div_mul_eq_div_div, div_mul_eq_div_div,
    Real.sqrt_div (show 0 ≤ 2/R by positivity), Real.sqrt_div (show 0 ≤ 2/L by positivity)]
  exact capped_diff (zero_le_one.trans hx)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hL hLR))
    (Real.sqrt_pos_of_pos hq.1) (Real.sqrt_le_one.mpr hq.2)

end JointEntropy.Grid.Quart

