import JointEntropy.TenPlane
import JointEntropy.MidProjection

/-! Take the tall-plane limit on one fixed sheet. The prices do not
depend on z. The projection bill therefore uses the same lengths and
the original bad mass that occur in the two-layer estimate. -/
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Ten
open MidTall

theorem mid_projection {U : Set ℝ} {I : ℝ → Set ℝ} {S R r : ℝ}
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hr : admissible r) :
    let b := (volume.restrict U).real {y | 0 < height 0.173 (I y)}
    midAreaPrice r U I ≤ 1+b^2 := by
  intro b
  let V := ∫ y in U, height 0.173 (I y)
  let T := rawT2 b 6.208 (volume.restrict U) (fun y => height 0.173 (I y))
  let C := 1-midAreaPrice r U (firstRowsAt 0.173 I)
  obtain ⟨hh,hh₂,hD,hs'⟩ := mid_coefficients_limit (p := 6.208) (by norm_num)
  have ht := ((((tendsto_const_nhds (x := 1-midAreaPrice r U I)).sub
    (hh.mul_const C)).add (hD.mul_const (b^2))).sub (hh₂.mul_const T)).add (hs'.mul_const V)
  have he : 0 ≤ 1-midAreaPrice r U I-0*C+1*b^2-0*T+0*V := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (2.05:ℝ)] with z hz
    exact mid_tall_plane hU hlen hS hUs hR hs hI hr (by norm_num) hz rfl
  linarith only [he]

end JointEntropy.Ten
