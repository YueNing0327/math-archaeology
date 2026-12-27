import JointEntropy.OctRate
import JointEntropy.MidFirstSlope

/-! Polynomial tests for eight-normal.md §5 (8). On each closed interval
the Bernstein monomials (β-a)^i (b-β)^(n-i) are nonnegative. Clearing
denominators gives degree three, three and four respectively. -/
open Set
namespace JointEntropy.Oct

variable {β : ℝ}

theorem reserve_poly_fifth (ha : 0.194 ≤ β) (hb : β ≤ 0.25) :
    let w := (1/6)*(1-β)/β
    let L := 2.608-5*β
    (1+w)*(0.2309*(L+w-0.256)+0.0122) ≤ β-1+L := by
  have hβ : 0 < β := by linarith only [ha]
  have hx := sub_nonneg.mpr ha
  have hy := sub_nonneg.mpr hb
  dsimp only
  field_simp
  linarith only [pow_nonneg hx 3, pow_nonneg hy 3, mul_nonneg hx (pow_nonneg hy 2),
    mul_nonneg hy (pow_nonneg hx 2)]

theorem reserve_poly_third (ha : 0.25 ≤ β) (hb : β ≤ 0.42) :
    let w := (1/6)*(1-β)/β
    let L := 2.09-3*β
    (1+w)*((25/103)*(L+w-0.256)+0) ≤ β-1+L := by
  have hβ : 0 < β := by linarith only [ha]
  have hx := sub_nonneg.mpr ha
  have hy := sub_nonneg.mpr hb
  dsimp only
  field_simp
  linarith only [pow_nonneg hx 3, pow_nonneg hy 3, mul_nonneg hx (pow_nonneg hy 2),
    mul_nonneg hy (pow_nonneg hx 2)]

theorem reserve_poly_wide (ha : 0.42 ≤ β) (hb : β ≤ 1) :
    let w := (1/6)*(1-β)/β
    let L := 2*(1-β)/(1+β)
    (1+w)*((25/103)*(L+w-0.256)+0) ≤ β-1+L := by
  have hβ : 0 < β := by linarith only [ha]
  have hx := sub_nonneg.mpr ha
  have hy := sub_nonneg.mpr hb
  dsimp only
  field_simp
  linarith only [pow_nonneg hx 4, pow_nonneg hy 4, mul_nonneg hx (pow_nonneg hy 3),
    mul_nonneg hy (pow_nonneg hx 3), mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 2)]

end JointEntropy.Oct
