import JointEntropy.HexGeoYCompose
import JointEntropy.HexGeoYFacet

/-! six-small-geometry.md §3. On an individual affine face, the lower
curvature bound along y is -n*(10.8+7.2), for either label. -/
open Real Set
namespace JointEntropy.Hex.Eval

theorem chord_y {positive : Bool} {n R m a k u l r t : ℝ}
    (hf : Face a k) (hn : 0 ≤ n) (hm : m ∈ Icc 0 M)
    (hu : u ∈ Icc 0 0.6932) (hl : 0 ≤ l) :
    Chord (18*n) l r (fun y => patch positive a k n R m u y t) := by
  refine chord_of_convex ⟨convex_Icc _ _, ?_⟩ (by positivity)
  intro y hy z hz v w hv hw hvw
  have h₁ := mul_le_mul_of_nonneg_left ((convex_facet_y hf hu hl).2 hy hz hv hw hvw) hn
  let H := (1+0.157+u)*M+u-R*(log u+u)
  cases positive
  · have h₂ := mul_le_mul_of_nonneg_left ((P_shift_concave hu hl t).2 hy hz hv hw hvw) hn
    have h₃ := congrArg (fun s => s*(H+(R-1)*t-(1+n)*sixNegative t)) hvw
    simp only [smul_eq_mul, patch, Bool.false_eq_true, ite_false, H] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]
  · have h₂ := mul_le_mul_of_nonneg_left ((J_shift_concave hm hu hl).2 hy hz hv hw hvw) hn
    have h₃ := congrArg (fun s => s*(H-(1-R+m)*u-C m)) hvw
    simp only [smul_eq_mul, patch, ite_true, H] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]

end JointEntropy.Hex.Eval
