import JointEntropy.HexLargeFirstRaw
import JointEntropy.HexFirstEntropy

/-! Transfer only the horizontal entropy term back to the original
sheet. The vertical charge is still the unshifted retained price. -/
open MeasureTheory Set
namespace JointEntropy.Hex
variable {U : Set ℝ} {I : ℝ → Set ℝ} {R M : ℝ}

theorem large_first
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite) :
    1-areaPrice U (firstRowsAt 0.157 I) ≤
      (∫ y in U, retained (firstHeightAt 0.157 (I y))) +
      2.0472*(1+ρ)*correctedEntropyAt 0.157 U I := by
  refine (large_first_raw hU hlen hS hUs hR hs hI hf).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (entropy_first hU hlen hS hUs hR hs hI hf) (by norm_num)

end JointEntropy.Hex
