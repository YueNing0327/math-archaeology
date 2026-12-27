import JointEntropy.IntervalDefs

/-! Directed rounding for signed fixed-point numerators. -/
namespace JointEntropy.Cert

theorem floor_le (x : ℤ) {y : ℤ} (hy : 0 < y) : ((x / y : ℤ) : ℝ) ≤ (x:ℝ)/y := by
  rw [le_div_iff₀ (Int.cast_pos.mpr hy), ← Int.cast_mul, Int.cast_le]
  exact Int.ediv_mul_le _ hy.ne'

theorem le_ceil (x : ℤ) {y : ℤ} (hy : 0 < y) : (x:ℝ)/y ≤ ((-(-x/y) : ℤ) : ℝ) := by
  rw [Int.cast_neg, le_neg, ← neg_div, ← Int.cast_neg]
  exact floor_le (-x) hy

end JointEntropy.Cert
